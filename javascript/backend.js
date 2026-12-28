// manyan -backend and -backend-* (docs/backends.md), as manyan.c's bk_*
// does them, byte for byte, with Node's HTTP, gzip and SHA-256 in place of
// curl and tar. The checker is a native program, run outside WebAssembly.
// Keep it in step with manyan.c: tests/backends_parity.py compares the two.
//
// Text of JSON and of tar entries is kept as latin1, a character for each
// byte, so that what is written back is what was read.

import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import http from "node:http";
import https from "node:https";
import { constants } from "node:os";
import { posix } from "node:path";
import { pipeline } from "node:stream/promises";
import tls from "node:tls";
import { fileURLToPath } from "node:url";
import { createGunzip } from "node:zlib";

const RELEASES = "https://github.com/soasme/tlaplus-mc-standalone/releases/download";
const INDEX = "https://github.com/soasme/tlaplus-mc-standalone/releases/latest/download/index.json";
const ERROR = 255;

export class Die extends Error {
  constructor(message, who = "manyan") { super(`${who}: ${message}`); }
}
const die = (message) => { throw new Die(message); };
export const tlDie = (message) => { throw new Die(message, "tlasm"); };
const say = (line) => process.stderr.write(line + "\n");

export const text = (latin) => Buffer.from(latin, "latin1").toString();   // latin1 bytes as a string
export const bytes = (string) => Buffer.from(string).toString("latin1");   // and back

/* ------------------------------------------------------------------ files */

export function read(path) {
  try { return fs.readFileSync(path, "latin1"); } catch { return null; }
}

const exists = (path) => { try { fs.accessSync(path); return true; } catch { return false; } };
/** The names in path, in the file system's order, as manyan.c's readdir has
    them: it settles which of two installs of one release is used. */
function list(path) {
  const names = [];
  try {
    const d = fs.opendirSync(path);
    for (let e; (e = d.readSync());) names.push(e.name);
    d.closeSync();
  } catch { /* none */ }
  return names;
}

/** path's tree removed, its directories made writable first; whether it is gone (#321). */
function remove(path) {
  const writable = (p) => {
    try {
      const st = fs.lstatSync(p);
      if (!st.isDirectory()) return;
      fs.chmodSync(p, st.mode | 0o700);
      for (const e of fs.readdirSync(p)) writable(`${p}/${e}`);
    } catch { /* rmSync says */ }
  };
  writable(path);
  try { fs.rmSync(path, { recursive: true, force: true }); } catch { return false; }
  return !exists(path);
}

function mkdirs(path) {
  try { fs.mkdirSync(path, { recursive: true }); } catch (e) {
    if (e.code !== "EEXIST") die(`cannot make ${path}`);
  }
}

const made = [];   // the scratch directories
const sweep = () => made.splice(0).forEach(remove);

/** A new directory in where, removed as this process exits. */
function scratch(where) {
  let dir;
  try { dir = fs.mkdtempSync(`${where}/.tmp-`); } catch { die(`cannot make a directory in ${where}`); }
  made.push(dir);
  return dir;
}

let reads;   // the scratch directory of what is read of the releases
const readDir = () => reads ??= scratch(process.env.TMPDIR || "/tmp");

/** A symlinked path (a manifest shared by projects) is written through. */
export function save(path, latin) {
  try { if (fs.lstatSync(path).isSymbolicLink()) path = fs.realpathSync(path); } catch { /* new */ }
  const staged = `${path}.tmp${process.pid}`;
  try {
    let mode;
    try { mode = fs.statSync(path).mode & 0o7777; } catch { /* new */ }
    fs.writeFileSync(staged, latin, "latin1");
    if (mode !== undefined) fs.chmodSync(staged, mode);
    fs.renameSync(staged, path);
  } catch {
    try { fs.unlinkSync(staged); } catch { /* not made */ }
    tlDie(`cannot write ${path}`);
  }
}

/* ------------------------------------------------------------------- JSON */

// manyan.c's json_parse and tl_write: keys keep their order, repeats and
// all, and numbers are written back as read, which JSON.parse cannot do.
// An object is {o: [[key, value]]}, a number {n: its text}.

const NUMBER = /[+-]?(?:0x[\da-f]+(?:\.[\da-f]*)?(?:p[+-]?\d+)?|(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?|inf(?:inity)?|nan)/iy;

/** The value of s at state.at, leniently: undefined where there is none. */
function parse(s, state, depth = 0) {
  const space = (and = "") => { while (s[state.at] && (" \t\r\n" + and).includes(s[state.at])) state.at++; };
  space();
  const c = s[state.at];
  if (depth > 64) return undefined;
  if (c === "{" || c === "[") {
    const items = [];
    for (state.at++;;) {
      space(",");
      if (s[state.at] === (c === "{" ? "}" : "]")) { state.at++; return c === "{" ? { o: items } : items; }
      let key;
      if (c === "{") {
        key = parse(s, state, depth + 1);
        if (typeof key !== "string") return undefined;
        space();
        if (s[state.at++] !== ":") return undefined;
      }
      const v = parse(s, state, depth + 1);
      if (v === undefined) return undefined;
      items.push(c === "{" ? [key, v] : v);
    }
  }
  if (c === '"') {
    let out = "";
    for (state.at++; s[state.at] !== '"'; state.at++) {
      let e = s[state.at];
      if (e === undefined) return undefined;
      if (e === "\\") {
        e = s[++state.at];
        if (e === undefined) return undefined;
        if (e === "u") {
          const hex = (i) => /^[\da-f]{4}$/i.test(s.slice(i, i + 4)) ? parseInt(s.slice(i, i + 4), 16) : -1;
          let u = hex(state.at + 1);
          if (u < 0) return undefined;
          state.at += 4;
          const low = u >= 0xd800 && u < 0xdc00 && s[state.at + 1] === "\\" && s[state.at + 2] === "u" ? hex(state.at + 3) : -1;
          if (low >= 0xdc00 && low < 0xe000) u = 0x10000 + (u - 0xd800) * 1024 + (low - 0xdc00), state.at += 6;
          out += bytes(String.fromCodePoint(u));
          continue;
        }
        e = { b: "\b", f: "\f", n: "\n", r: "\r", t: "\t" }[e] ?? e;
      }
      out += e;
    }
    state.at++;
    return out;
  }
  for (const [word, v] of [["true", true], ["false", false], ["null", null]])
    if (s.startsWith(word, state.at)) { state.at += word.length; return v; }
  NUMBER.lastIndex = state.at;
  const n = NUMBER.exec(s);
  if (!n) return undefined;
  state.at += n[0].length;
  return { n: n[0] };
}

const json = (s) => s === null ? undefined : parse(s, { at: 0 });
export const isObject = (j) => !!j && typeof j === "object" && Array.isArray(j.o);
export const get = (j, key) => isObject(j) ? j.o.find((kv) => kv[0] === key)?.[1] : undefined;
export const str = (j, key) => typeof get(j, key) === "string" ? get(j, key) : undefined;

export function put(j, key, v) {
  const at = j.o.find((kv) => kv[0] === key);
  if (at) at[1] = v;
  else j.o.push([key, v]);
}

const escaped = { "\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r", '"': '\\"', "\\": "\\\\" };
const quote = (s) => '"' + s.replace(/[\x00-\x1f"\\]/g, (c) => escaped[c] ?? "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0")) + '"';

/** j on lines of their own, but an array of scalars on one. */
export function write(j, depth = 0) {
  if (j === null || typeof j === "boolean") return String(j);
  if (typeof j === "string") return quote(j);
  if (j.n !== undefined) return j.n;
  const array = Array.isArray(j), items = array ? j : j.o;
  const [open, close] = array ? "[]" : "{}";
  if (!items.length) return open + close;
  if (array && items.every((v) => !Array.isArray(v) && !isObject(v))) return `[${items.map((v) => write(v)).join(",")}]`;
  const lines = items.map((v) => "  ".repeat(depth + 1) + (array ? write(v, depth + 1) : `${quote(v[0])}: ${write(v[1], depth + 1)}`));
  return `${open}\n${lines.join(",\n")}\n${"  ".repeat(depth)}${close}`;
}

/* -------------------------------------------------------------- downloads */

const env = (...names) => names.map((n) => process.env[n]).find((v) => v);

/** The proxy url is reached through, as curl takes it from the environment. */
function proxyOf(url) {
  const proxy = env("https_proxy", "HTTPS_PROXY", "all_proxy", "ALL_PROXY");
  if (!proxy) return null;
  const host = url.hostname.replace(/^\[|\]$/g, "").toLowerCase();
  for (let no of (env("no_proxy", "NO_PROXY") ?? "").split(",")) {
    no = no.trim().toLowerCase().replace(/^\./, "");
    if (no === "*" || (no && (host === no || host.endsWith("." + no)))) return null;
  }
  const given = proxy.includes("://") ? proxy : `http://${proxy}`, p = new URL(given);
  if (p.protocol !== "http:") throw new Error(`no ${p.protocol} proxies`);
  // URL drops a port of 80, which is not curl's 1080 for a proxy that names none
  const port = /:(\d+)$/.exec(given.slice("http://".length).split("/")[0])?.[1];
  return { host: p.hostname, port: port ?? 1080, user: decodeURIComponent(p.username), password: decodeURIComponent(p.password) };
}

/** The roots curl would trust: the file the environment names, else the
    system's, where Node.js can read them (22.15), with its own. */
export function roots() {
  const file = env("CURL_CA_BUNDLE", "SSL_CERT_FILE");
  if (file) return fs.readFileSync(file);
  const system = tls.getCACertificates?.("system");
  return system?.length ? [...tls.getCACertificates("default"), ...system] : undefined;
}

/** A TLS socket to url through proxy's CONNECT. */
function tunnel(proxy, url, ca) {
  const to = `${url.hostname}:${url.port || 443}`, headers = { Host: to };
  if (proxy.user) headers["Proxy-Authorization"] = "Basic " + Buffer.from(`${proxy.user}:${proxy.password}`).toString("base64");
  return new Promise((done, fail) => {
    http.request({ host: proxy.host, port: proxy.port, method: "CONNECT", path: to, headers })
      .on("connect", (res, socket) => {
        if (res.statusCode !== 200) return socket.destroy(), fail(new Error(`CONNECT: ${res.statusCode}`));
        const secure = tls.connect({ socket, servername: url.hostname, ca }, () => done(secure));
        secure.on("error", fail);
      })
      .on("error", fail).end();
  });
}

export async function response(url, ca, { method = "GET", headers = {}, body } = {}) {
  const proxy = proxyOf(url);
  const socket = proxy && await tunnel(proxy, url, ca);
  return new Promise((done, fail) => {
    // agent: false would make a connection of its own, past the tunnel's
    const by = socket ? { createConnection: () => socket } : { agent: false };
    https.request(url, { method, ca, ...by, headers: { "User-Agent": "manyan", Accept: "*/*", ...headers } }, done).on("error", fail).end(body);
  });
}

/** url's content in file; whether it was had. Only https, and file:// where the index came from one. */
async function tryFetch(url, file, local) {
  if (!url.startsWith("https://") && !(local && url.startsWith("file://"))) die(`${url} is not an https:// URL`);
  try {
    if (url.startsWith("file://")) {
      fs.copyFileSync(fileURLToPath(url), file);
      return true;
    }
    const ca = roots();
    for (let at = new URL(url), hops = 0; hops <= 50; hops++) {
      const res = await response(at, ca);
      if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location) {
        res.destroy();
        at = new URL(res.headers.location, at);
        if (at.protocol !== "https:") return false;
        continue;
      }
      if (res.statusCode >= 300) { res.destroy(); return false; }
      await pipeline(res, fs.createWriteStream(file));
      return res.complete;
    }
  } catch (e) {
    if (e instanceof Die) throw e;
  }
  return false;
}

async function fetch(url, file, local) {
  if (!await tryFetch(url, file, local)) die(`cannot download ${url}`);
}

async function sha256(file) {
  const hash = createHash("sha256");
  await pipeline(fs.createReadStream(file), hash);
  return hash.digest("hex");
}

/* -------------------------------------------------------------------- tar */

/** The entries of the .tar.gz at file, in turn: {name, type, link, mode, data},
    data the pieces of a file's content, to be read before the next entry. */
async function* entries(file) {
  const source = fs.createReadStream(file), gunzip = createGunzip();
  source.on("error", (e) => gunzip.destroy(e));
  const chunks = source.pipe(gunzip)[Symbol.asyncIterator]();
  let held = Buffer.alloc(0);
  async function* take(n) {
    while (n > 0) {
      if (!held.length) {
        const { value, done } = await chunks.next();
        if (done) throw new Error("the archive ends early");
        held = value;
      }
      const piece = held.subarray(0, n);
      held = held.subarray(piece.length);
      n -= piece.length;
      yield piece;
    }
  }
  async function all(n) {
    const pieces = [];
    for await (const p of take(n)) pieces.push(p);
    return Buffer.concat(pieces);
  }
  const field = (h, at, n) => h.toString("latin1", at, at + n).replace(/\0.*$/s, "");
  const number = (h, at, n) => {
    if (h[at] & 0x80) return h.subarray(at + 1, at + n).reduce((v, b) => v * 256 + b, h[at] & 0x7f);
    return parseInt(field(h, at, n).trim() || "0", 8);
  };
  let pax = {}, seen = 0;
  try {
    for (;;) {
      const h = await all(512);
      if (h.every((b) => !b)) break;
      const sum = h.reduce((v, b, i) => v + (i >= 148 && i < 156 ? 32 : b), 0);
      if (sum !== number(h, 148, 8)) throw new Error("not a tar header");
      const type = String.fromCharCode(h[156] || 48);
      let size = number(h, 124, 12);
      const meta = "xgLK".includes(type);
      if (!meta && pax.size !== undefined) size = Number(pax.size);
      if (!Number.isSafeInteger(size) || size < 0) throw new Error("bad size");
      const padding = (512 - size % 512) % 512;
      if (meta) {
        const body = (await all(size)).toString("latin1");
        await all(padding);
        if (type === "L") pax.path = body.replace(/\0.*$/s, "");
        else if (type === "K") pax.linkpath = body.replace(/\0.*$/s, "");
        else if (type === "x")
          for (let at = 0; at < body.length;) {
            const n = parseInt(body.slice(at), 10);
            if (!(n > 0)) throw new Error("bad pax record");
            const record = body.slice(body.indexOf(" ", at) + 1, at + n - 1), eq = record.indexOf("=");
            pax[record.slice(0, eq)] = record.slice(eq + 1);
            at += n;
          }
        continue;
      }
      const prefix = h.toString("latin1", 257, 263) === "ustar\0" ? field(h, 345, 155) : "";
      const name = pax.path ?? (prefix ? `${prefix}/` : "") + field(h, 0, 100);
      let left = type === "1" || type === "2" || type === "5" ? 0 : size;
      async function* data() {
        for await (const p of take(left)) {
          left -= p.length;
          yield p;
        }
      }
      yield { name, type, link: pax.linkpath ?? field(h, 157, 100), mode: number(h, 100, 8), data: data() };
      for await (const _ of data());   // what the caller left
      if (type !== "1" && type !== "2" && type !== "5") await all(padding);
      pax = {};
      seen++;
    }
    if (!seen) throw new Error("no entries");
    for (let more = await chunks.next(); !more.done; more = await chunks.next());   // the gzip trailer is checked
  } finally {
    source.destroy();
    gunzip.destroy();
  }
}

/** Every entry of the archive is inside its one directory, name/. */
async function checkEntries(archive, name) {
  try {
    for await (const e of entries(archive)) {
      const line = e.type === "5" && !e.name.endsWith("/") ? `${e.name}/` : e.name;
      if (!(line === name || line.startsWith(`${name}/`)) || line.split("/").includes(".."))
        die(`the archive of ${name} has ${text(line)} outside of ${name}/; nothing installed`);
    }
  } catch (e) {
    if (e instanceof Die) throw e;
    die(`cannot read the archive of ${name}`);
  }
}

/** archive unpacked into the directory x, writing nothing outside it: no
    entry goes through a symlink, and no link points out. */
async function unpack(archive, x) {
  const links = [];
  const within = (path) => {   // x/path, each directory to it a true one, made if need be
    const parts = path.split("/").filter((p) => p && p !== ".");
    if (!parts.length || parts.includes("..")) throw new Error("not inside");
    let at = x;
    for (const part of parts.slice(0, -1)) {
      at = `${at}/${text(part)}`;
      try { fs.mkdirSync(at); } catch { if (!fs.lstatSync(at).isDirectory()) throw new Error("through a link"); }
    }
    return `${at}/${text(parts.at(-1))}`;
  };
  for await (const e of entries(archive)) {
    const at = within(e.name);
    if (e.type === "5") {
      try { fs.mkdirSync(at); } catch { if (!fs.lstatSync(at).isDirectory()) throw new Error("not a directory"); }
      continue;
    }
    fs.rmSync(at, { force: true });
    if (e.type === "2") {
      const to = posix.normalize(posix.join(posix.dirname(e.name), e.link));
      if (e.link.startsWith("/") || to === ".." || to.startsWith("../")) throw new Error("a link out");
      fs.symlinkSync(text(e.link), at);
      links.push(at);
    } else if (e.type === "1") {
      const from = within(e.link);
      if (!fs.lstatSync(from).isFile()) throw new Error("a link to no file");
      fs.linkSync(from, at);
    } else if (e.type === "0" || e.type === "7") {
      let mode = (e.mode & 0o755) | 0o600;
      if (!(mode & 0o100)) mode &= ~0o111;
      await pipeline(e.data, fs.createWriteStream(at, { flags: "wx", mode }));
    } else throw new Error(`an entry of type ${e.type}`);
  }
  const top = fs.realpathSync(x);
  for (const link of links) {   // a chain of links may lead out where each alone does not
    const to = follow(top, link.slice(x.length + 1));
    if (to !== top && !to.startsWith(`${top}/`)) throw new Error("a link out");
  }
}

/** Where path leads from the directory at, its links followed, there or not. */
function follow(at, path) {
  const left = path.split("/");
  for (let hops = 0; left.length;) {
    const part = left.shift();
    if (part === "" || part === ".") continue;
    const next = part === ".." ? posix.dirname(at) : `${at === "/" ? "" : at}/${part}`;
    let to;
    try { to = part === ".." ? undefined : fs.readlinkSync(next); } catch { /* no link */ }
    if (to === undefined) { at = next; continue; }
    if (++hops > 40) throw new Error("links without end");
    if (to.startsWith("/")) at = "/";
    left.unshift(...to.split("/"));
  }
  return at;
}

/* ------------------------------------------------- the index and installs */

function target() {
  const os = { darwin: "macos", linux: "linux" }[process.platform], arch = { arm64: "arm64", x64: "x86_64" }[process.arch];
  if (!os || !arch) die("there are no prebuilt checkers for this system");
  return `${os}-${arch}`;
}

/** Whether s is safe as a path component: a checker's name or a version. */
const word = (s) => /^[A-Za-z0-9_+][A-Za-z0-9._+-]*$/.test(s);
const hex = (s) => /^[0-9a-f]{64}$/.test(s);

let dir;
/** $MANYAN_HOME/backends, else under the user's data directory. */
function cache() {
  if (dir) return dir;
  const { MANYAN_HOME: home, XDG_DATA_HOME: xdg, HOME: h } = process.env;
  if (home) dir = `${home}/backends`;
  else if (xdg) dir = `${xdg}/manyan/backends`;
  else if (h) dir = process.platform === "darwin" ? `${h}/Library/Application Support/manyan/backends` : `${h}/.local/share/manyan/backends`;
  else die("set MANYAN_HOME: there is no home directory");
  if (!dir.startsWith("/")) dir = `./${dir}`;
  return dir;
}

function indexUrl(release) {
  if (release) return `${process.env.MANYAN_BACKENDS_RELEASES || RELEASES}/${text(release)}/index.json`;
  return process.env.MANYAN_BACKENDS_INDEX || INDEX;
}

/** The index of the target's checkers: the latest release's, or release's.
    With no release in it where need is false and it cannot be had. */
async function index(release, need = true) {
  const url = indexUrl(release), file = `${readDir()}/index.json`;
  const l = { local: url.startsWith("file://"), v: [], all: [] };
  if (need) await fetch(url, file, l.local);
  else if (!await tryFetch(url, file, l.local)) return l;
  const j = json(read(file)), a = get(j, "artifacts");
  if (!Array.isArray(a) || str(j, "release") === undefined) die(`${url} is not a release index`);
  l.release = str(j, "release");
  if (!word(l.release)) die(`${url} has a bad release`);  // written into installed.json and a pin
  l.all = a;
  const mine = target();
  for (const e of a) {
    const [c, v, t, u, s] = ["checker", "version", "target", "url", "sha256"].map((k) => str(e, k));
    if ([c, v, t, u, s].includes(undefined)) die(`${url} has an entry with no checker, version, target, url or sha256`);
    if (t !== mine) continue;
    if (!word(c) || !word(v) || !hex(s)) die(`${url} has a bad entry for ${text(c)}`);
    l.v.push({ name: c, version: v, release: l.release, sha: s, where: text(u) });
  }
  return l;
}

const find = (l, name, version) => l.v.find((c) => c.name === name && (!version || c.version === version));
const where = (name, version) => `${cache()}/${name}/${version}-${target()}`;

/** A version tag's numbers, as tl_version reads them. */
function numbers(s) {
  const v = [0n, 0n, 0n], parts = s.replace(/^v/, "").split(".");
  for (let i = 0; i < 3 && /^\d{1,18}/.test(parts[i] ?? ""); i++) {
    v[i] = BigInt(parts[i].match(/^\d+/)[0]);
    if (!/^\d+$/.test(parts[i])) break;
  }
  return v;
}

/** The installed checkers, the one released last first; name, if given, only. */
function installed(name) {
  const l = [], mine = `-${target()}`;
  for (const t of list(cache())) {
    if (t.startsWith(".") || (name && name !== t)) continue;
    for (const e of list(`${cache()}/${t}`)) {
      if (e.length <= mine.length || !e.endsWith(mine)) continue;
      const at = `${cache()}/${t}/${e}`, j = json(read(`${at}/installed.json`));
      const [c, v, r, s] = ["checker", "version", "release", "sha256"].map((k) => str(j, k));
      if ([c, v, r, s].includes(undefined) || text(c) !== t) continue;
      l.push({ name: c, version: v, release: r, sha: s, where: at });
    }
  }
  return l.sort((a, b) => {
    const x = numbers(a.release), y = numbers(b.release), i = x.findIndex((n, k) => n !== y[k]);
    return i < 0 ? 0 : x[i] < y[i] ? 1 : -1;
  });
}

const have = (c) => installed(c.name).find((h) => h.version === c.version && h.sha === c.sha);

/** c of the index, downloaded, checked and installed (or already there). */
async function install(from, c) {
  const at = where(c.name, c.version);
  let got = have(c);   // once: another process may remove it before a second look (#667)
  if (got) return got;
  say(`manyan: installing ${c.name} ${c.version} for ${target()}`);
  mkdirs(cache());
  const tmp = scratch(cache()), archive = `${tmp}/archive.tar.gz`, x = `${tmp}/x`;
  await fetch(c.where, archive, from.local);
  const sum = await sha256(archive);
  if (sum !== c.sha) die(`${c.where} has SHA-256 ${sum}, not the index's ${c.sha}; nothing installed`);
  await checkEntries(archive, c.name);
  mkdirs(x);
  try { await unpack(archive, x); } catch { die(`cannot unpack ${archive}`); }
  try { fs.accessSync(`${x}/${c.name}/bin/${c.name}`, fs.constants.X_OK); } catch { die(`the archive of ${c.name} has no bin/${c.name}; nothing installed`); }
  save(`${x}/installed.json`, `{"checker": "${c.name}", "version": "${c.version}", "target": "${target()}", "release": "${from.release}", "sha256": "${c.sha}"}\n`);
  mkdirs(`${cache()}/${c.name}`);
  for (let tries = 0;; tries++) {   // at is the whole install or none: rename is atomic
    try { fs.renameSync(x, at); break; } catch (e) {
      if ((got = have(c))) return got;   // an install of the same made meanwhile (#320)
      if (tries || (e.code !== "EEXIST" && e.code !== "ENOTEMPTY")) die(`cannot move the install to ${at}: ${strerror(e)}`);
      if (!remove(at)) die(`cannot remove ${at}, which is not this install`);
    }
  }
  return { name: c.name, version: c.version, release: from.release, sha: c.sha, where: at };
}

export const strerror = (e) => ({ EACCES: "Permission denied", EPERM: "Operation not permitted", ENOENT: "No such file or directory",
                           ENOTDIR: "Not a directory", EISDIR: "Is a directory", EEXIST: "File exists", ENOTEMPTY: "Directory not empty",
                           ENOSPC: "No space left on device", EROFS: "Read-only file system", ELOOP: "Too many levels of symbolic links" })[e.code] ?? e.code;

/* ----------------------------------------------------- the pin and locate */

/** The directory of the tlasm.json at or above from, as tlasm_nearest builds it; null for none. */
export function nearest(from) {
  for (let p = from;; p += "../") {
    const stat = (path) => { try { return fs.statSync(path, { bigint: true }); } catch { return null; } };
    const found = stat(`${p}tlasm.json`), here = stat(`${p}.`), up = here && stat(`${p}..`);
    if (found) return p;
    if (!up || (here.dev === up.dev && here.ino === up.ino)) return null;
  }
}

/** path made absolute through its links, its separators /, or null. */
export function realpath(path) {
  try {
    const real = fs.realpathSync(path || ".");
    return process.platform === "win32" ? real.replace(/\\/g, "/") : real;
  } catch {
    return null;
  }
}

/** Whether pattern matches rel: * any characters of one component, but not the
 *  "." that begins one; every other character itself. */
function glob(pattern, rel, first = true) {
  let p = 0, r = 0;
  for (; p < pattern.length && pattern[p] !== "*"; p++, r++) {
    if (pattern[p] !== rel[r]) return false;
    first = rel[r] === "/";
  }
  if (p === pattern.length) return r === rel.length;
  if (first && rel[r] === ".") return false;
  for (;; r++) {
    if (glob(pattern.slice(p + 1), rel.slice(r), false)) return true;
    if (r >= rel.length || rel[r] === "/") return false;
  }
}

/** Whether a pattern of list matches the directory rel. */
export const matches = (list, rel) => Array.isArray(list) && list.some((p) => typeof p === "string" && glob(p, rel));

/** The directory of the workspace that lists the project at from, else from:
 *  the first "workspace" above it, as peek reads manifests, is the only one
 *  asked. */
export function workspaceRoot(from, peek) {
  const real = realpath(from);
  if (real === null) return from;
  for (let p = from, below = "";;) {
    const top = realpath(p);
    if (top === null || top === below) break;   // the file system's root is its own parent
    const ws = get(peek(p), "workspace");
    if (ws !== undefined) {
      if (top === real) return p;
      const under = top.endsWith("/") ? top : `${top}/`;
      const rel = real.startsWith(under) ? bytes(real.slice(under.length)) : null;
      if (rel !== null && matches(get(ws, "members"), rel) && !matches(get(ws, "exclude"), rel)) return p;
      break;
    }
    below = top, p += "../";
  }
  return from;
}

/** The manifest of the directory dir; one that cannot be read, or is no JSON
 *  object, is none: a check does not fail for it. */
function lenient(dir) {
  const j = json(read(`${dir}tlasm.json`));
  return isObject(j) ? j : undefined;
}

/** The project's directory: the nearest one with a tlasm.json, or the root of
 *  the workspace that lists it (docs/tlasm.md, Workspaces); null for none. */
export function root(from) {
  const found = nearest(from);
  return found === null ? null : workspaceRoot(found, lenient);
}

/** The manifest's text, or null if there is none: one that cannot be read is an error. */
export function manifest(path) {
  try { return fs.readFileSync(path, "latin1"); } catch (e) {
    if (e.code !== "ENOENT") tlDie(`${path}: cannot read it: ${strerror(e)}`);
    return null;
  }
}

/** Whether s is JSON as RFC 8259 has it, which parse reads more than. */
function isJson(s) {
  try { JSON.parse(s); return true; } catch { return false; }
}

export function parseManifest(text, what) {
  // As tl_parse: RFC 8259, no more than parse reads, up to a NUL (#349).
  if (text.startsWith("\xef\xbb\xbf")) tlDie(`${what} starts with a byte order mark`);
  const s = text.split("\0")[0], j = isJson(s) ? parse(s, { at: 0 }) : undefined;   // undefined past its depth
  if (j === undefined) tlDie(`${what} is not valid JSON`);
  if (!isObject(j)) tlDie(`${what} is not a JSON object`);
  const v = get(j, "tlasm"), n = v?.n === undefined ? undefined : Number(v.n);
  if (n === undefined || n < 1) tlDie(`${what} has no "tlasm": 1`);
  if (n !== 1 && n !== 2) tlDie(`${what} is of tlasm ${Number(n.toPrecision(6))}, newer than this manyan's 2`);
  return j;
}

/** What the project pins for name: {version, release, sha}. */
function pinned(from, name) {
  const r = from === null ? null : root(from), path = `${r}tlasm.json`, s = r === null ? null : manifest(path);
  if (s === null) return {};
  const b = get(parseManifest(s, path), "backends"), p = get(b, name);
  if (b !== undefined && !isObject(b)) tlDie(`${path}: "backends" is not an object`);
  if (typeof p === "string") return { version: p };
  if (isObject(p)) return { version: str(p, "version"), release: str(p, "release"), sha: str(get(p, "sha256"), target()) };
  if (p !== undefined) tlDie(`${path}: backends.${text(name)} is neither a version nor an object`);
  return {};
}

/** The release that had name's version, by the latest release's versions.json;
    unread, its URL, where the file cannot be had. */
async function releaseOf(name, version, sha) {
  const latest = indexUrl(), slash = latest.lastIndexOf("/");
  if (slash < 0) return {};
  const url = `${latest.slice(0, slash + 1)}versions.json`, file = `${readDir()}/versions.json`;
  const j = await tryFetch(url, file, url.startsWith("file://")) ? json(read(file)) : undefined, c = get(j, "checkers");
  if (!isObject(c)) return { unread: url };
  const v = get(get(c, name), version);
  for (const e of Array.isArray(v) ? v : []) {   // newest first
    const r = str(e, "release"), h = str(get(e, "sha256"), target());
    if (r && word(r) && h && (!sha || h === sha)) return { release: r };
  }
  return {};
}

/** name's version (none: the latest) in release's index, or with no release in
    the latest, else in the one versions.json names; and the index it is of. */
async function locate(name, version, release, sha) {
  let from = await index(release), c = find(from, name, version), unread;
  if (!c && version && !release) {
    const had = await releaseOf(name, version, sha);
    unread = had.unread;
    if (had.release) {
      const old = await index(had.release);
      if ((c = find(old, name, version))) from = old;
    }
  }
  if (c) return { from, c };
  const has = from.v.map((e) => ` ${e.name}@${e.version}`).join(""), other = find(from, name);
  die(`no ${name}${version ? ` ${text(version)}` : ""} for ${target()} in release ${text(from.release)}; it has:${has}` +
      (other ? `\nmanyan: to pin one: manyan -backend-pin ${name}@${other.version}` : "") +
      (unread ? `\nmanyan: an older release may have it, but cannot read ${unread}` : ""));
}

/** The checker NAME[@VERSION] names: the version given, else the project's pin,
    else the newest installed, else the index's; installed first if need be. */
async function resolve(from, name, version, warn) {
  const pin = pinned(from, name);
  version ||= pin.version;
  const ours = pin.version !== undefined && version === pin.version;   // the pin's release and hash are of its version
  const release = ours ? pin.release : undefined, sha = ours ? pin.sha : undefined;
  if (release !== undefined && !word(release)) die(`not a release: ${text(release)}`);
  if (warn && ours && (release === undefined || sha === undefined))
    say(`manyan: ${name} ${text(version)} pin has no ${release !== undefined ? `hash for ${target()}` : "release"}; run \`manyan -backend-pin ${name}@${text(version)}\` to complete it`);
  const got = installed(name).find((h) => !version || h.version === version);
  if (got) {
    if (sha !== undefined && got.sha !== sha)
      die(`${name} ${text(version)} is installed with SHA-256 ${text(got.sha)}, not the pin's ${text(sha)}; run -backend-remove ${name}@${text(version)}`);
    return got;
  }
  const at = await locate(name, version, release, sha);
  if (sha !== undefined && at.c.sha !== sha)
    die(`${name} ${text(version)} has SHA-256 ${at.c.sha} in release ${text(at.from.release)}, not the pin's ${text(sha)}; nothing installed`);
  return install(at.from, at.c);
}

/** manyan -backend-pin NAME[@VERSION]: its version into the project's tlasm.json. */
async function pin(name, version) {
  const found = root(""), path = `${found ?? ""}tlasm.json`, s = manifest(path);
  const c = await resolve(version ? found ?? "" : null, name, version, false);   // @VERSION, from the pin's release if it is the pin's (#318)
  const m = s === null ? { o: [["tlasm", { n: "1" }]] } : parseManifest(s, path);
  let b = get(m, "backends");
  if (b === undefined) put(m, "backends", b = { o: [] });
  if (!isObject(b)) tlDie(`${path}: "backends" is not an object`);
  const old = get(b, name), h = { o: [] }, was = str(old, "version"), release = was === undefined ? undefined : str(old, "release");
  const kept = was === c.version && (release === undefined || release === c.release) ? get(old, "sha256") : undefined;   // of this archive (#319)
  if (isObject(kept)) for (const [t, v] of kept.o) if (typeof v === "string") put(h, t, v);
  // every system's hash in the release's index, so a pin made here protects the others
  let from = await index(undefined, false);
  if (from.release === undefined || from.release !== c.release) from = await index(c.release, false);
  if (from.release === undefined) say(`manyan: cannot read the index of release ${text(c.release)}: only ${target()}'s hash is pinned`);
  for (const e of from.all) {
    const [n, v, t, sum] = ["checker", "version", "target", "sha256"].map((k) => str(e, k));
    if (n !== name || v !== c.version || !word(t) || !hex(sum)) continue;
    const had = t !== target() ? str(h, t) : c.sha;
    if (had !== undefined && had !== sum)
      die(`${name} ${c.version} for ${t} has SHA-256 ${sum} in release ${text(c.release)}, not ${text(had)}; ${path} is left as it was`);
    put(h, t, sum);
  }
  put(h, target(), c.sha);
  put(b, name, { o: [["version", c.version], ["release", c.release], ["sha256", h]] });
  save(path, write(m) + "\n");
  process.stdout.write(`${path}: ${name} ${text(c.version)}\n`);
}

/* -------------------------------------------------------------------- run */

const OWN = ["-coordinator", "-join", "-jit", "-symbolic", "-length", "-cinit", "-max-error", "-run-dir", "-typecheck", "-lint",
             "-fmt", "-allow-io", "-vacuity", "-strict", "-minimize", "-stack", "-integers", "-validateTrace", "-mcp", "-result",
             "-timeout", "-memory"];

// Apalache's spelling of what Manyan's flags mean there: [arity, to].
const APALACHE = { "-config": [1, "--config="], "-deadlock": [0, "--no-deadlock"], "-length": [1, "--length="], "-inv": [1, "--inv="],
                   "-cinit": [1, "--cinit="], "-max-error": [1, "--max-error="], "-run-dir": [1, "--run-dir="], "-symbolic": [0, ""] };

/** The checker's arguments for Manyan's, as bk_translate. family: 1 takes
    TLC's command line, 2 is Apalache's, 0 has only what its checker.json says,
    and -config. The last argument is the module. */
function translate(name, family, run, args, tmp) {
  const spec = args.at(-1);
  if (spec === undefined || spec.startsWith("-")) die(`${name}: no module to check`);
  const strings = [];
  for (const r of run) strings.push(typeof r === "string" ? text(r) : null);
  const has = (p) => !!family || strings.some((s) => s?.includes(p));
  if (!has("{module}")) die(`${name}: its checker.json has no "run" that takes {module}; nothing was run`);
  const takes = has("{config}");
  const a = [];
  for (const s of strings) {
    if (s === null || s.startsWith("-") || s.includes("{")) break;
    a.push(s);
  }
  const prefix = a.length;
  let config, metadir = false;
  for (let i = 0; i < args.length - 1; i++) {
    const f = args[i];
    if (f === "--") {   // the rest is the checker's, as written
      for (; ++i < args.length - 1; a.push(args[i])) if (args[i] === "-metadir" && i + 1 < args.length - 1) metadir = true;
      break;
    }
    if (family === 1) {
      if (!f.startsWith("-")) { a.push(f); continue; }   // an option's value, as -config MDP.cfg's (#324)
      if (OWN.includes(f)) die(`${f} is Manyan's own, which ${name} has no counterpart of; nothing was run`);
      if (f[1] === "D") die(`${f} is a Java option: set JAVA_TOOL_OPTIONS=${f} for a Java checker; nothing was run`);
      if (i + 1 < args.length - 1 && f === "-metadir") metadir = true;
      a.push(f === "-noTE" ? "-noGenerateSpecTE" : f === "-noTEBin" ? "-noGenerateSpecTEBin" : f);
      continue;
    }
    const known = family === 2 ? Object.hasOwn(APALACHE, f) : f === "-config" && takes;
    if (!known) die(`${name} has no counterpart of ${f}; nothing was run`);
    const [arity, to] = APALACHE[f];
    if (i + arity > args.length - 2) die(`${f} takes an argument`);
    if (f === "-inv" && family === 2 && !/^[A-Za-z0-9_,]*$/.test(args[i + 1]))
      die(`${name}: Apalache's --inv takes operator names, as Inv or InvA,InvB, not ${args[i + 1]}; nothing was run`);
    if (f === "-config") config = args[i + 1];
    else if (family === 2 && to) a.push(arity ? to + args[i + 1] : to);
    i += arity;
  }
  const stem = spec.length > 4 && spec.endsWith(".tla") ? spec.slice(0, -4) : spec;
  if (config === undefined && family !== 1) {   // as Manyan's, the module's .cfg
    try { fs.accessSync(`${stem}.cfg`, fs.constants.R_OK); config = `${stem}.cfg`; } catch { /* none */ }
  }
  if (family === 2) {
    if (config !== undefined) a.push(`--config=${config}`);
    a.push(stem !== spec ? spec : `${spec}.tla`);
  } else if (family === 1) {
    if (!metadir) a.push("-metadir", tmp);   // or the states are kept in ./states
    a.push(spec);
  } else {   // checker.json's arguments, the config's left out where there is none
    for (let i = prefix; i < strings.length; i++) {
      const s = strings[i] ?? "";
      if (s.includes("{config}") && config === undefined) {
        if (s.includes("{module}")) die(`${name}: its checker.json takes the module and the config in one argument; nothing was run`);
        const before = i > prefix ? strings[i - 1] ?? "" : "";
        if (s === "{config}" && a.length > prefix && before.startsWith("-") && !before.includes("=") && !before.includes("{module}")) a.pop();   // its flag
        continue;
      }
      let t = s;
      for (const [key, value] of [["{config}", config], ["{module}", spec], ["{tmp}", tmp]]) t = t.replace(key, () => value);
      a.push(t);
    }
  }
  return a;
}

/** The status Manyan reports for the checker's: those it has; any other is 255. */
function statusOf(name, family, code, signal, deadlock) {
  if (signal) {
    say(`manyan: ${name} killed by signal ${constants.signals[signal]}; reporting ${ERROR}`);
    return ERROR;
  }
  if (family === 2 && code === 12 && deadlock) return 11;
  if ([0, 1, 10, 11, 12, 13, 14, 75, 76, 77, 150, 151, 255].includes(code)) return code;
  say(`manyan: ${name} exited ${code}, which has no Manyan status; reporting ${ERROR}`);
  return ERROR;
}

let child;   // the checker while it runs
let ran;   // whether one was started: from then on SIGINT is its own, as in manyan.c

/** exe run, its output going on as it comes; with scan, its last bytes are kept. */
function execute(exe, args, scan) {
  return new Promise((done) => {
    let tail = Buffer.alloc(0);
    const failed = () => { child = undefined; say(`manyan: cannot run ${exe}`); done({ code: ERROR, tail }); };
    try { child = spawn(exe, args, { stdio: ["inherit", scan ? "pipe" : "inherit", "inherit"] }); } catch { return failed(); }
    ran = true;
    child.on("error", failed);
    child.stdout?.on("data", (chunk) => {
      if (!process.stdout.write(chunk)) {
        child?.stdout.pause();
        process.stdout.once("drain", () => child?.stdout.resume());
      }
      tail = Buffer.concat([tail, chunk]).subarray(-8191);
    });
    child.on("close", (code, signal) => {
      if (!child) return;
      child = undefined;
      done({ code, signal, tail });
    });
  });
}

/* The project's tlasm packages, as far as -backend tlc needs them (docs/tlasm.md). */

export const fileName = (path) => path.slice(path.lastIndexOf("/") + 1);

/** A package's file path, as tl_file has it: no part empty, ".", "..", or
 *  starting with "-", and no "\\". */
export const packagePath = (path) => path.split("/").every((n) => n !== "" && n !== "." && n !== ".." && !n.startsWith("-") && !n.includes("\\"));
export const moduleName = (name) => /^[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*\.tla$/.test(name);
export const ends = (s, end) => s.length > end.length && s.endsWith(end);

/** A URL tlasm takes from a lock, as tl_url with a file:// one. */
export function packageUrl(url) {
  if (/(^|[/:@])-/.test(url) || url.includes(" ") || url.includes("::")) return false;
  if (/^(https|ssh|file):\/\//.test(url)) return true;
  const colon = url.indexOf(":"), at = url.indexOf("@");
  return colon >= 0 && at >= 0 && at < colon && !url.includes("://") && !url.slice(0, colon).includes("/");
}

/** tlasm.lock's packages: {name, git, commit, tag, files, hash}, and of a
 *  member's, taken by path, {path, version} too, its git and commit "path:PATH". */
export function locked(lock) {
  const all = get(lock, "packages");
  // one badly merged or edited by hand may have no package for what it
  // requires: installed as it is, it would remove modules (#1508). A workspace's
  // members require theirs in "members".
  const members = get(lock, "members");
  const tables = [lock, ...(isObject(members) ? members.o.map(([, m]) => m) : [])]
    .flatMap((t) => [get(t, "requires"), get(t, "devRequires")]);
  for (const t of tables)
    for (const [name] of isObject(t) ? t.o : [])
      if (get(all, name) === undefined) tlDie(`tlasm.lock: no package for ${text(name)}, which it requires; delete tlasm.lock and run manyan -sync`);
  if (!isObject(all)) return [];
  return all.o.map(([name, j]) => {
    let [git, commit, hash, files] = ["git", "commit", "hash", "files"].map((k) => get(j, k));
    const path = str(j, "path");
    const bad = typeof hash !== "string" || hash.length !== 71 || !Array.isArray(files) || (path !== undefined
      ? path !== "." && !packagePath(path)
      : typeof git !== "string" || typeof commit !== "string" || !packageUrl(git) || !/^[0-9a-f]{40,}$/.test(commit));
    if (bad) tlDie(`tlasm.lock: a bad entry for ${text(name)}`);
    if (path !== undefined) git = commit = `path:${path}`;
    for (const f of files)
      if (typeof f !== "string" || !packagePath(f) || (ends(f, ".tla") && !moduleName(fileName(f))))
        tlDie(`${text(name)}: not a file's path: ${typeof f === "string" ? text(f) : ""}`);
    return { name, git, commit, tag: str(j, "tag"), files, hash, path, version: str(j, "version") };
  });
}

/** What the link tlasm_modules/NAME of a member's file is to be. */
export const linkTo = (p, file) => text(p.path === "." ? `../${file}` : `../${p.path}/${file}`);

/** Whether dir takes no symlink, so a member's file there is a copy. */
export function noLinks(dir) {
  const probe = `${dir}/.tlasm-link${process.pid}`;
  try { fs.symlinkSync("x", probe, "file"); } catch { return true; }
  try { fs.unlinkSync(probe); } catch { /* gone */ }
  return false;
}

export function isLink(path, target) {
  try {
    const got = fs.readlinkSync(path);
    return (process.platform === "win32" ? got.replace(/\\/g, "/") : got) === target;
  } catch {
    return false;
  }
}

export const symlinked = (path) => { try { return fs.lstatSync(path).isSymbolicLink(); } catch { return false; } };

/** Whether dir holds ps's files, each package's of its hash, and no other
 *  module: a member's as links, a git package's as files. */
export function syncedAs(dir, ps) {
  const listed = new Set(ps.flatMap((p) => p.files.map((f) => text(fileName(f)))));
  if (list(dir).some((f) => f.length > 4 && f.endsWith(".tla") && !listed.has(f))) return false;
  const digest = (latin) => createHash("sha256").update(latin, "latin1").digest("hex");
  return ps.every((p) => {
    let lines = "";
    for (const f of p.files) {
      const at = `${dir}/${text(fileName(f))}`;
      if (p.path !== undefined ? !isLink(at, linkTo(p, f)) && (symlinked(at) || !noLinks(dir)) : symlinked(at)) return false;
      const data = read(at);
      if (data === null) return false;
      lines += `${digest(data)}  ${fileName(f)}\n`;
    }
    return `sha256:${digest(lines)}` === p.hash;
  });
}

/* ------------------------------------------------------------- workspaces */

/** The manifest of the directory dir, or undefined. */
export function peek(dir) {
  const path = `${dir}tlasm.json`, s = manifest(path);
  return s === null ? undefined : parseManifest(s, path);
}

/** The directory of member rel of w, as a prefix of a path. */
export const memberDir = (w, rel) => (rel ? `${w.root}${text(rel)}/` : w.root);

const isDirectory = (path) => { try { return fs.statSync(path).isDirectory(); } catch { return false; } };

/** Adds to out the directories under the root that pattern names from rel. */
function expand(at, rel, pattern, out) {
  const slash = pattern.indexOf("/");
  const part = slash < 0 ? pattern : pattern.slice(0, slash), rest = slash < 0 ? null : pattern.slice(slash + 1);
  const take = (next) => (rest === null ? out.push(next) : expand(at, next, rest, out));
  if (!part.includes("*")) return take(rel ? `${rel}/${part}` : part);
  let names = [];
  try { names = fs.readdirSync(`${at}${text(rel)}` || ".", { encoding: "latin1" }); } catch { /* none */ }
  for (const name of names) {
    const next = rel ? `${rel}/${name}` : name;
    if (glob(part, name) && isDirectory(`${at}${text(next)}`)) take(next);
  }
}

const isTwo = (j) => Number(get(j, "tlasm")?.n) === 2;

/** A manifest with a path dependency says "tlasm": 2, checked as it is read:
 *  a lock that is current resolves nothing. */
function pathVersion(j, rel) {
  for (const key of ["dependencies", "devDependencies"]) {
    const t = get(j, key);
    if (isObject(t) && t.o.some(([, d]) => get(d, "path") !== undefined) && !isTwo(j))
      tlDie(`${text(rel)}${rel ? "/" : ""}tlasm.json: a path dependency needs "tlasm": 2`);
  }
}

/** The project at at, its manifest given, and its workspace's members:
 *  {root, workspace, v: [{rel, manifest}]}, the root's own first, its rel "". */
export function workspaceOf(at, own) {
  const w = { root: at, workspace: false, v: [{ rel: "", manifest: own }] };
  pathVersion(own, "");
  const ws = get(own, "workspace");
  if (ws === undefined) return w;
  w.workspace = true;
  if (!isTwo(own)) tlDie('tlasm.json: a "workspace" needs "tlasm": 2');
  const members = get(ws, "members"), exclude = get(ws, "exclude");
  if (!Array.isArray(members) || (exclude !== undefined && !Array.isArray(exclude)))
    tlDie('tlasm.json: "workspace" takes a "members" array, and an "exclude" one if wanted');
  for (const p of [...members, ...(exclude ?? [])])
    if (typeof p !== "string" || !packagePath(p)) tlDie('tlasm.json: "workspace" lists what is not a path under the root');
  for (const pattern of members) {
    const dirs = [];
    expand(at, "", pattern, dirs);
    for (const rel of dirs) {
      if (matches(exclude, rel) || w.v.some((m) => m.rel === rel)) continue;
      const dir = memberDir(w, rel), m = peek(dir);
      if (m === undefined) {
        if (pattern.includes("*")) continue;
        tlDie(`workspace member ${text(rel)} has no tlasm.json`);
      }
      if (get(m, "workspace") !== undefined) tlDie(`${text(rel)}/tlasm.json: a workspace member cannot have a "workspace"`);
      let locks = true;
      try { fs.lstatSync(`${dir}tlasm.lock`); } catch { locks = false; }
      if (locks) tlDie(`${text(rel)}/tlasm.lock: a workspace has one lock, at its root; delete this one`);
      pathVersion(m, rel);
      w.v.push({ rel, manifest: m });
    }
  }
  w.v = [w.v[0], ...w.v.slice(1).sort((a, b) => (a.rel < b.rel ? -1 : a.rel > b.rel ? 1 : 0))];
  w.v.forEach((m, i) => {
    for (const other of w.v.slice(0, i)) {
      const name = str(m.manifest, "name");
      if (name !== undefined && str(other.manifest, "name") === name) tlDie(`${text(other.rel) || "the root"} and ${text(m.rel)} are both named ${text(name)}`);
    }
  });
  return w;
}

/** The dependencies and devDependencies of w's manifests, each a table. */
export const tables = (w) => w.v.flatMap((m) => ["dependencies", "devDependencies"].map((k) => get(m.manifest, k)));

/** The jars tlasm_modules holds of the packages the project of the spec in from
 *  names itself, as tlasm.lock lists them, in name order, each after a ":" (#559). */
function projectJars(from) {
  const r = root(from);
  if (r === null) return "";
  const lock = manifest(`${r}tlasm.lock`), own = manifest(`${r}tlasm.json`);
  if (lock === null || own === null) return "";
  const ps = locked(parseManifest(lock, "tlasm.lock")), w = workspaceOf(r, parseManifest(own, "tlasm.json"));
  const named = (name) => tables(w).some((t) => get(t, name) !== undefined);
  const jars = ps.filter((p) => named(p.name)).flatMap((p) => p.files.filter((f) => ends(f, ".jar")).map(fileName));
  if (!jars.length) return "";
  const modules = `${r}tlasm_modules`;
  if (!syncedAs(modules, ps)) die("tlasm_modules does not match tlasm.lock; run manyan -sync");
  return jars.sort().map((j) => {
    if (modules.includes(":") || j.includes(":")) die(`a class path cannot hold ${modules}/${text(j)}`);
    return `:${modules}/${text(j)}`;
  }).join("");
}

/** The project's tlasm_modules, which TLC is to search as Manyan does, or null
 *  where there is none or the user names a TLA-Library (#1014). */
function projectLibrary(from) {
  const r = root(from);
  if (r === null || process.env.JAVA_TOOL_OPTIONS?.includes("-DTLA-Library=")) return null;
  const modules = `${r}tlasm_modules`;
  try { return fs.statSync(modules).isDirectory() ? modules : null; } catch { return null; }
}

async function runChecker(args) {
  if (args.length < 3) die("usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC");
  const [name, version] = split(args[1]);
  if (!word(name) || (version !== undefined && !word(version))) die(`not a checker NAME[@VERSION]: ${args[1]}`);
  const spec = args.at(-1), from = spec.slice(0, spec.lastIndexOf("/") + 1), c = await resolve(from, name, version, true);
  const run = get(json(read(`${c.where}/${name}/checker.json`)), "run");
  const family = ["tlc", "tlc-rs", "bbcvc-tla-rs"].includes(name) ? 1 : name === "apalache" ? 2 : 0;
  const tmp = scratch(process.env.TMPDIR || "/tmp");
  const a = translate(name, family, Array.isArray(run) ? run : [], args.slice(2), tmp);
  // TLC's own script gives it its jar alone and no property: with a project's
  // jars or tlasm_modules, run its Java as the script does
  let exe = `${c.where}/${name}/bin/${name}`, argv = a;
  const jars = name === "tlc" ? projectJars(from) : "", library = name === "tlc" ? projectLibrary(from) : null;
  if (jars || library !== null) {
    if (library?.includes(":")) die(`TLA-Library cannot name a directory with a ':': ${library}`);
    exe = `${c.where}/${name}/jre/bin/java`;
    argv = ["-XX:+UseParallelGC", ...(library === null ? [] : [`-DTLA-Library=${library}`]),
            "-cp", `${c.where}/${name}/lib/tla2tools.jar${jars}`, "tlc2.TLC", ...a];
  }
  say(`manyan: running ${name} ${text(c.version)}`);
  const { code, signal, tail } = await execute(exe, argv, family === 2);
  return statusOf(name, family, code, signal, tail.includes("The outcome is: Deadlock"));
}

/* --------------------------------------------------------------- commands */

function split(arg) {
  const at = arg.indexOf("@");
  return at < 0 ? [arg, undefined] : [arg.slice(0, at), arg.slice(at + 1)];
}

async function command(args) {
  const verb = args[0].slice("-backend".length);
  if (!verb) return runChecker(args);
  const [name, version] = args[1] === undefined ? [] : split(args[1]);
  if (verb === "-list" && (args.length === 1 || (args.length === 2 && args[1] === "-all"))) {
    if (args.length === 2)
      for (const c of (await index()).v) process.stdout.write(`${c.name} ${c.version}${installed(c.name).some((h) => h.version === c.version) ? " (installed)" : ""}\n`);
    else
      for (const c of installed()) process.stdout.write(`${text(c.name)} ${text(c.version)} ${target()} release ${text(c.release)}\n`);
    return 0;
  }
  if (args.length === 2 && word(name) && (version === undefined || word(version))) {
    if (verb === "-install") {
      const at = await locate(name, version), got = await install(at.from, at.c);
      process.stdout.write(`${text(got.name)} ${text(got.version)}: ${got.where}\n`);
      return 0;
    }
    if (verb === "-remove") {
      const at = version !== undefined ? where(name, version) : `${cache()}/${name}`;
      if (!exists(at)) die(`${name}${version !== undefined ? ` ${version}` : ""} is not installed`);
      // out of place whole first, as an install comes: a removal stopped part-way leaves none
      const gone = scratch(cache());
      try { fs.chmodSync(at, fs.statSync(at).mode | 0o700); } catch { /* rename says */ }
      try { fs.renameSync(at, `${gone}/old`); } catch { die(`cannot remove ${at}`); }
      if (!remove(gone)) die(`cannot remove ${at}`);
      return 0;
    }
    if (verb === "-pin") {
      await pin(name, version);
      return 0;
    }
  }
  process.stderr.write("usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC | -backend-list [-all] | -backend-install NAME[@VERSION] | -backend-remove NAME[@VERSION] | -backend-pin NAME[@VERSION]\n");
  return ERROR;
}

/** A signal ends the checker and this, and removes what was being made. */
function catchEnds() {
  for (const signal of ["SIGINT", "SIGTERM", "SIGHUP"]) {
    const end = async () => {
      if (signal === "SIGINT" && ran) return;   // the checker is interrupted; this goes on to clean up
      if (child) {
        const checker = child;
        if (checker.exitCode === null && checker.signalCode === null) {
          checker.kill(signal);
          const kill = setTimeout(() => checker.kill("SIGKILL"), 10000);
          await new Promise((done) => checker.once("exit", done));
          clearTimeout(kill);
        }
      }
      sweep();
      process.removeAllListeners(signal);
      process.kill(process.pid, signal);
    };
    process.on(signal, end);
  }
}

/** manyan's command line args, args[0] starting with -backend: its exit status. */
export async function backend(args) {
  if (process.platform === "win32") {
    say("manyan: -backend needs a system with fork, which this build's has not");
    return ERROR;
  }
  catchEnds();
  process.on("exit", sweep);
  try {
    return await command(args);
  } catch (e) {
    if (!(e instanceof Die)) throw e;
    say(e.message);
    return ERROR;
  } finally {
    sweep();
  }
}
