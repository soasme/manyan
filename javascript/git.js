// As much of git as tlasm needs, with no git to run (#1432): a repository's
// tags, its HEAD, and the files of a commit, read from a directory (file://)
// or asked of a server, over https (smart HTTP) or through the system's ssh,
// in protocol version 2, or 0 where the server answers so. SHA-1
// repositories only. Ref names are latin1 strings, ids hexadecimal ones.
// What is read is untrusted: it is bounded, and what is not as git writes it
// is an error, never a crash.

import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { delimiter, join } from "node:path";
import { fileURLToPath } from "node:url";
import { inflateSync } from "node:zlib";
import { response, roots } from "./backend.js";

const TYPES = { 1: "commit", 2: "tree", 3: "blob", 4: "tag" };
const OFS = 6, REF = 7;
const MAX_OBJECT = 256 * 2 ** 20;   // one object, and one server's answer
const MAX_UNPACKED = 1024 * 2 ** 20;   // all the objects of one pack
const MAX_CHAIN = 500;   // deltas on deltas: git's own repacking stops at 250
const bad = (what) => { throw new Error(`bad git data: ${what}`); };
const inflate = (data, options) => inflateSync(data, { maxOutputLength: MAX_OBJECT, ...options });
const oid = (type, data) => createHash("sha1").update(`${type} ${data.length}\0`).update(data).digest("hex");

/* ------------------------------------------------------------------ packs */

/** The entry at offset at of a pack: {type, data, base, end}, base the offset
 *  or the id of a delta's. */
function entry(pack, at) {
  let p = at;
  const byte = () => p < pack.length ? pack[p++] : bad("a pack cut short");
  let c = byte(), size = c & 15;
  const type = (c >> 4) & 7;
  for (let by = 16; c & 0x80; by *= 128) c = byte(), size += (c & 0x7f) * by;
  if (!(size <= MAX_OBJECT)) bad("an object too large");
  let base;
  if (type === OFS) {
    c = byte();
    let back = c & 0x7f;
    while (c & 0x80) {
      c = byte(), back = (back + 1) * 128 + (c & 0x7f);
      if (back > at) bad("a delta of no object");
    }
    base = at - back;
    if (!back || base < 12) bad("a delta of no object");
  } else if (type === REF) {
    if (p + 20 > pack.length) bad("a pack cut short");
    base = pack.toString("hex", p, p += 20);
  } else if (!TYPES[type]) bad(`an object of type ${type}`);
  const { buffer, engine } = inflate(pack.subarray(p), { info: true });
  if (buffer.length !== size) bad("an object of another size than it says");
  return { type, data: buffer, base, end: p + engine.bytesWritten };
}

/** The object delta makes of source. */
function patch(source, delta) {
  let p = 0;
  const byte = () => p < delta.length ? delta[p++] : bad("a delta cut short");
  const size = () => {
    let n = 0, by = 1, c;
    do c = byte(), n += (c & 0x7f) * by, by *= 128; while (c & 0x80 && n <= MAX_OBJECT);
    return n <= MAX_OBJECT ? n : bad("an object too large");
  };
  if (size() !== source.length) bad("a delta of another object");
  const out = Buffer.alloc(size());
  let at = 0;
  while (p < delta.length) {
    const op = byte();
    if (op & 0x80) {
      let from = 0, n = 0;
      for (let i = 0; i < 4; i++) if (op & (1 << i)) from += byte() * 256 ** i;
      for (let i = 0; i < 3; i++) if (op & (16 << i)) n += byte() * 256 ** i;
      n ||= 0x10000;
      if (from + n > source.length || at + n > out.length) bad("a delta past its object");
      at += source.copy(out, at, from, from + n);
    } else {
      if (!op || p + op > delta.length || at + op > out.length) bad("a delta past its object");
      at += delta.copy(out, at, p, p += op);
    }
  }
  if (at !== out.length) bad("a short delta");
  return out;
}

/** The objects of a whole pack, added to store by the ids their content has. */
function unpack(pack, store) {
  const end = pack.length - 20;
  if (end < 12 || pack.toString("latin1", 0, 4) !== "PACK") bad("not a pack");
  if (!createHash("sha1").update(pack.subarray(0, end)).digest().equals(pack.subarray(end))) bad("a pack of another checksum");
  let total = 0;
  const at = new Map();
  let waiting = [];   // deltas whose base has not come
  const resolve = (e) => {
    const base = typeof e.base === "string" ? store.get(e.base) : at.get(e.base);
    if (!base) return false;
    add(e.at, base.type, patch(base.data, e.data));
    return true;
  };
  const add = (offset, type, data) => {
    if ((total += data.length) > MAX_UNPACKED) bad("a pack too large");
    const o = { type, data };
    at.set(offset, o);
    store.set(oid(type, data), o);
  };
  for (let p = 12, n = pack.readUInt32BE(8); n > 0; n--) {
    const e = { at: p, ...entry(pack.subarray(0, end), p) };
    p = e.end;
    if (TYPES[e.type]) add(e.at, TYPES[e.type], e.data);
    else if (!resolve(e)) waiting.push(e);
  }
  for (let before = -1, pass = 0; waiting.length && waiting.length !== before && pass < MAX_CHAIN; pass++) {
    before = waiting.length;
    waiting = waiting.filter((e) => !resolve(e));
  }
  if (waiting.length) bad("a delta with no base");
}

/* ------------------------------------------------------------ directories */

const file = (path) => { try { return fs.readFileSync(path); } catch { return null; } };

/** The git directory path names, looked for as upload-pack does, or null. */
function gitDir(path) {
  for (const end of ["/.git", "", ".git/.git", ".git"]) {
    let dir = path + end;
    const link = file(dir)?.toString().match(/^gitdir: (.*?)\r?\n?$/)?.[1];
    if (link) dir = link.startsWith("/") ? link : `${dir}/../${link}`;
    const common = file(`${dir}/commondir`)?.toString().trim();
    const shared = !common ? dir : common.startsWith("/") ? common : `${dir}/${common}`;
    if (file(`${dir}/HEAD`) && fs.existsSync(`${shared}/objects`)) return { dir, shared };
  }
  return null;
}

/** The offset the version 2 index idx gives id, or undefined. */
function offsetIn(idx, id) {
  if (idx.length < 1032 || idx.readUInt32BE(0) !== 0xff744f63 || idx.readUInt32BE(4) !== 2) return undefined;
  const want = Buffer.from(id, "hex"), fan = (i) => idx.readUInt32BE(8 + 4 * i), n = fan(255), names = 1032;
  for (let low = want[0] ? fan(want[0] - 1) : 0, high = fan(want[0]); low < high;) {
    const mid = (low + high) >> 1, c = idx.compare(want, 0, 20, names + 20 * mid, names + 20 * mid + 20);
    if (c < 0) low = mid + 1;
    else if (c > 0) high = mid;
    else {
      const offset = idx.readUInt32BE(names + 24 * n + 4 * mid);
      return offset < 0x80000000 ? offset : Number(idx.readBigUInt64BE(names + 28 * n + 8 * (offset - 0x80000000)));
    }
  }
  return undefined;
}

/** The objects and refs of the repository at path. */
function local(path) {
  const repo = gitDir(path);
  if (!repo) return null;
  const objects = [], seen = new Map();
  const addObjects = (dir, depth) => {
    objects.push(dir);
    for (const line of depth < 5 ? (file(`${dir}/info/alternates`)?.toString() ?? "").split("\n") : [])
      if (line && !line.startsWith("#")) addObjects(line.startsWith("/") ? line : `${dir}/${line}`, depth + 1);
  };
  addObjects(`${repo.shared}/objects`, 0);
  const packs = objects.flatMap((dir) => {
    let names;
    try { names = fs.readdirSync(`${dir}/pack`); } catch { return []; }
    return names.filter((n) => n.endsWith(".idx")).map((n) => ({ idx: file(`${dir}/pack/${n}`), path: `${dir}/pack/${n.slice(0, -4)}.pack` }));
  });

  const get = (id, depth = 0) => {
    if (!seen.has(id)) {
      const o = load(id, depth);
      if (o && oid(o.type, o.data) !== id) bad(`object ${id} is not of its id`);
      seen.set(id, o);
    }
    return seen.get(id);
  };
  const load = (id, depth) => {
    for (const dir of objects) {
      const loose = file(`${dir}/${id.slice(0, 2)}/${id.slice(2)}`);
      if (!loose) continue;
      const raw = inflate(loose), nul = raw.indexOf(0);
      const header = /^(commit|tree|blob|tag) (\d+)$/.exec(raw.toString("latin1", 0, nul));
      if (!header || Number(header[2]) !== raw.length - nul - 1) bad(`object ${id}`);
      return { type: header[1], data: raw.subarray(nul + 1) };
    }
    for (const p of packs) {
      const offset = offsetIn(p.idx, id);
      if (offset !== undefined) return packed(p.data ??= fs.readFileSync(p.path), offset, depth);
    }
    return undefined;
  };
  const packed = (pack, offset, depth) => {
    if (depth > MAX_CHAIN) bad("a chain of deltas too long");
    const e = entry(pack, offset);
    if (TYPES[e.type]) return { type: TYPES[e.type], data: e.data };
    const base = typeof e.base === "string" ? get(e.base, depth + 1) : packed(pack, e.base, depth + 1);
    return base ? { type: base.type, data: patch(base.data, e.data) } : bad("a delta with no base");
  };

  const refs = new Map();   // name: id
  for (const line of (file(`${repo.shared}/packed-refs`)?.toString("latin1") ?? "").split("\n")) {
    const m = line.match(/^([0-9a-f]{40}) (.*)$/);
    if (m) refs.set(m[2], m[1]);
  }
  const walk = (name) => {
    let found;
    try { found = fs.readdirSync(`${repo.shared}/${name}`, { withFileTypes: true, encoding: "latin1" }); } catch { return; }
    for (const e of found) {
      const ref = `${name}/${e.name}`;
      if (e.isDirectory()) walk(ref);
      else {
        const id = file(`${repo.shared}/${Buffer.from(ref, "latin1")}`)?.toString("latin1").trim();
        if (/^[0-9a-f]{40}$/.test(id) && !ref.endsWith(".lock")) refs.set(ref, id);
      }
    }
  };
  walk("refs");

  let head = file(`${repo.dir}/HEAD`).toString("latin1").trim();
  for (let i = 0; i < 5 && head.startsWith("ref: "); i++) {
    const name = head.slice(5);
    head = refs.get(name) ?? "";
  }
  return { get, refs, head, peeled: new Map() };
}

/* --------------------------------------------------------------- the wire */

const pkt = (line) => (Buffer.byteLength(line, "latin1") + 4).toString(16).padStart(4, "0") + line;

/** The pkt-lines of data from at: a line, or a flush (0) or delimiter (1), each
 *  with where the next starts; it stops at one that data cuts short. */
function* packets(data, at = 0) {
  while (at + 4 <= data.length) {
    const head = data.toString("latin1", at, at + 4), n = /^[0-9a-f]{4}$/.test(head) ? parseInt(head, 16) : -1;
    if (n < 0 || n === 3) bad("not a pkt-line");
    if (at + n > data.length) return;
    const line = n >= 4 ? data.subarray(at + 4, at + n) : n;
    if (n >= 4 && line.toString("latin1", 0, 4) === "ERR ") throw new Error(line.toString("latin1", 4).trim());
    at += n < 4 ? 4 : n;
    yield [line, at];
  }
}

/** The pkt-lines of an answer, the whole of it. */
function lines(data) {
  const found = [];
  let end = 0;
  for (const [line, next] of packets(data)) found.push(line), end = next;
  if (end !== data.length) bad("an answer cut short");
  return found;
}

const textOf = (line) => line.toString("latin1").replace(/\n$/, "");

/** The server's advertisement at the start of data, {version, lines, end},
 *  or null if data does not hold all of it yet. */
function advertisement(data) {
  const found = [];
  let service = false;
  for (const [line, end] of packets(data)) {
    if (line === 0) {
      if (!service) return { version: found.length && textOf(found[0]) === "version 2" ? 2 : 0, lines: found, end };
      service = false;
    } else if (!found.length && line[0] === 35) service = true;   // http's "# service", and its flush
    else found.push(line);
  }
  return null;
}

/** A request's answer from an https server: {data, url}, url where redirects led. */
async function http(url, options) {
  const ca = roots();
  for (let at = new URL(url), hops = 0; hops <= 20; hops++) {
    const res = await response(at, ca, options);
    if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location && !options.body) {
      res.destroy();
      const to = new URL(res.headers.location, at);
      if (to.protocol !== "https:") break;
      if (to.host === at.host) to.username = at.username, to.password = at.password;
      at = to;
      continue;
    }
    if (res.statusCode !== 200) { res.destroy(); throw new Error(`HTTP ${res.statusCode}`); }
    const pieces = [];
    let size = 0;
    for await (const piece of res) {
      if ((size += piece.length) > MAX_OBJECT) { res.destroy(); bad("an answer too large"); }
      pieces.push(piece);
    }
    if (!res.complete) bad("a cut answer");
    return { data: Buffer.concat(pieces), url: at };
  }
  throw new Error("redirected too far");
}

const PROTOCOL = { "Git-Protocol": "version=2" };

/** upload-pack at url, over https: talk(make) sends what make says of the
 *  advertisement, if anything, and gives {version, lines, reply}. */
function https(url) {
  let base = url.replace(/\/+$/, ""), greeted;
  const greet = async () => {
    const { data, url: at } = await http(`${base}/info/refs?service=git-upload-pack`, { headers: PROTOCOL });
    at.search = "";
    base = at.href.replace(/\/info\/refs$/, "");
    return advertisement(data) ?? bad("no advertisement");
  };
  return async (make) => {
    const said = await (greeted ??= greet()), body = make(said);
    if (!body) return said;
    const headers = { "Content-Type": "application/x-git-upload-pack-request", Accept: "application/x-git-upload-pack-result",
                      ...(said.version === 2 ? PROTOCOL : {}) };
    return { ...said, reply: lines((await http(`${base}/git-upload-pack`, { method: "POST", body, headers })).data) };
  };
}

const env = (name) => process.env[name] || undefined;
const runs = (path) => { try { fs.accessSync(path, fs.constants.X_OK); return fs.statSync(path).isFile(); } catch { return false; } };

/** Whether there is an ssh to run. */
export const hasSsh = () => !!(env("GIT_SSH_COMMAND") ?? env("GIT_SSH")) || (process.env.PATH ?? "").split(delimiter).some((d) => runs(join(d || ".", "ssh")));

/** {to, port, path} of an ssh:// or user@host:path URL: nothing ssh, or the
 *  server's git-upload-pack, would take for an option. */
function sshTarget(url) {
  let to, port, path;
  if (url.startsWith("ssh://")) {
    const m = /^ssh:\/\/([^/]*?)(?::(\d*))?(\/.*)$/.exec(url);
    if (!m) bad("an ssh URL with no path");
    const decoded = (s) => s.replace(/%([0-9a-fA-F]{2})/g, (_, h) => String.fromCharCode(parseInt(h, 16)));
    to = decoded(m[1]).replace(/\[|\]/g, ""), port = m[2] || undefined, path = decoded(m[3]).replace(/^\/~/, "~");
  } else {
    const colon = url.indexOf(":");
    to = url.slice(0, colon), path = url.slice(colon + 1);
  }
  const host = to.slice(to.lastIndexOf("@") + 1);
  if (!host || to.startsWith("-") || host.startsWith("-") || !path || path.startsWith("-") || url.includes("\0")) bad("an ssh URL");
  return { to, port, path };
}

/** upload-pack at url through the system's ssh, the transport only, as git runs
 *  it: an ssh for each talk. */
function ssh(url) {
  return (make) => new Promise((done, fail) => {
    const { to, port, path } = sshTarget(url);
    const word = (latin) => Buffer.from(latin, "latin1").toString();
    const args = ["-o", "SendEnv=GIT_PROTOCOL", ...(port ? ["-p", port] : []), word(to), word(`git-upload-pack '${path.replace(/'/g, "'\\''")}'`)];
    const command = env("GIT_SSH_COMMAND"), options = { stdio: ["pipe", "pipe", "inherit"], env: { ...process.env, GIT_PROTOCOL: "version=2" } };
    const child = command ? spawn("sh", ["-c", `${command} "$@"`, command, ...args], options) : spawn(env("GIT_SSH") ?? "ssh", args, options);
    const pieces = [];
    let size = 0, said, failed;
    const stop = (e) => { failed ??= e; child.kill(); };
    child.on("error", fail);
    child.stdin.on("error", () => {});   // its exit status says
    child.stdout.on("data", (piece) => {
      pieces.push(piece);
      if ((size += piece.length) > MAX_OBJECT) return stop(new Error("an answer too large"));
      if (said || failed) return;
      try {
        said = advertisement(Buffer.concat(pieces));
        if (said) child.stdin.end(make(said) ?? Buffer.from("0000"));
      } catch (e) { stop(e); }
    });
    child.on("close", (status) => {
      try {
        if (failed) throw failed;
        const reply = said && lines(Buffer.concat(pieces).subarray(said.end));
        if (status || !said) throw new Error(`ssh: exit ${status}`);
        done({ ...said, reply });
      } catch (e) { fail(e); }
    });
  });
}

/** A version 2 command. */
const request = (command, args) => Buffer.from(pkt(`command=${command}\n`) + pkt("agent=manyan\n") + "0001" + args.map((a) => pkt(`${a}\n`)).join("") + "0000", "latin1");

/** {refs, peeled, head} of the server's branches and tags. */
async function listed(talk) {
  const { version, lines: advertised, reply } = await talk(({ version }) =>
    version === 2 ? request("ls-refs", ["peel", "ref-prefix HEAD", "ref-prefix refs/heads/", "ref-prefix refs/tags/"]) : null);
  const refs = new Map(), peeled = new Map();
  let head = "";
  for (const line of version === 2 ? reply : advertised) {
    if (typeof line === "number") continue;
    const [id, name, ...more] = textOf(line).split("\0")[0].split(" ");
    if (!/^[0-9a-f]{40}$/.test(id) || !name) bad("a ref");
    if (name === "HEAD") head = id;
    else if (name.endsWith("^{}")) peeled.set(name.slice(0, -3), id);
    else if (name.startsWith("refs/")) refs.set(name, id);
    const through = more.find((a) => a.startsWith("peeled:"));
    if (through) peeled.set(name, through.slice(7));
  }
  return { refs, peeled, head };
}

/** The pack of the wanted ids, only their own commits if shallow. */
async function fetched(talk, wants, shallow) {
  const { version, reply } = await talk(({ version, lines: advertised }) => {
    if (version === 2) return request("fetch", ["ofs-delta", "no-progress", ...(shallow ? ["deepen 1"] : []), ...wants.map((w) => `want ${w}`), "done"]);
    const offered = advertised.length ? textOf(advertised[0]).split("\0")[1]?.split(" ") ?? [] : [];
    const caps = " side-band-64k ofs-delta agent=manyan";
    return Buffer.from(wants.map((w, i) => pkt(`want ${w}${i ? "" : caps}\n`)).join("") +
      (shallow && offered.includes("shallow") ? pkt("deepen 1\n") : "") + "0000" + pkt("done\n"), "latin1");
  });
  const pieces = [];
  let pack = version !== 2;
  for (const line of reply) {
    if (typeof line === "number") continue;
    if (!pack) pack = textOf(line) === "packfile";
    else if (line[0] === 1) pieces.push(line.subarray(1));
    else if (line[0] === 3) throw new Error(line.toString("latin1", 1).trim());
  }
  return Buffer.concat(pieces);
}

/* ------------------------------------------------------------ repository */

/** A tree entry's mode as git reads it, whatever way it was written. */
function canonical(mode) {
  const m = parseInt(mode, 8), kind = m & 0o170000;
  if (kind === 0o100000) return m & 0o100 ? "100755" : "100644";
  return kind === 0o040000 ? "40000" : kind === 0o120000 ? "120000" : "160000";
}

/** The repository at url: its objects are asked for as they are needed. */
export class Repo {
  constructor(url) {
    this.url = url;
    this.local = url.startsWith("file://");
    this.talk = this.local ? null : url.startsWith("https://") ? https(url) : ssh(url);
    this.store = new Map();
  }

  /** {refs, peeled, head}, read once; it throws if the repository cannot be. */
  async open() {
    if (this.info) return this.info;
    if (!this.local) return this.info = await listed(this.talk);
    const found = local(fileURLToPath(Buffer.from(this.url, "latin1").toString()));
    if (!found) throw new Error("not a git repository");
    this.get = found.get;
    return this.info = found;
  }

  get(id) { return this.store.get(id); }

  /** id's object, through the tags that name it. */
  peel(id) {
    let o = this.get(id);
    for (let i = 0; o?.type === "tag" && i < 10; i++) o = this.get(id = o.data.toString("latin1", 7, 47));
    return o && { ...o, id };
  }

  /** The tags, [name, commit] each, in the byte order of their names. */
  async tags() {
    const { refs, peeled } = await this.open();
    return [...refs.keys()].filter((r) => r.startsWith("refs/tags/")).sort().map((r) =>
      [r.slice(10), peeled.get(r) ?? (this.local ? this.peel(refs.get(r))?.id : undefined) ?? refs.get(r)]);
  }

  async head() { return (await this.open()).head; }

  /** Whether the commit id's objects are had. */
  async fetch(id) {
    const had = () => this.peel(id)?.type === "commit";
    const { refs } = await this.open();
    if (had() || this.local) return had();
    try {
      unpack(await fetched(this.talk, [id], true), this.store);
    } catch { /* a server that gives no commit by name: all its branches and tags */ }
    if (had()) return true;
    const wants = [...new Set([...refs].filter(([r]) => r.startsWith("refs/heads/") || r.startsWith("refs/tags/")).map(([, i]) => i))];
    if (wants.length) unpack(await fetched(this.talk, wants, false), this.store);
    return had();
  }

  /** The entries of the tree id: {mode, name, id}. */
  tree(id) {
    const o = this.get(id);
    if (o?.type !== "tree") throw new Error("not a tree");
    const found = [];
    for (let p = 0; p < o.data.length;) {
      const space = o.data.indexOf(32, p), nul = space < 0 ? -1 : o.data.indexOf(0, space);
      if (nul < 0 || nul + 21 > o.data.length) bad("a tree");
      found.push({ mode: canonical(o.data.toString("latin1", p, space)), name: o.data.toString("latin1", space + 1, nul), id: o.data.toString("hex", nul + 1, nul + 21) });
      p = nul + 21;
    }
    return found;
  }

  /** The id of the tree of the commit id. */
  root(id) {
    const m = /^tree ([0-9a-f]{40})\n/.exec(this.peel(id).data.toString("latin1", 0, 46));
    return m ? m[1] : bad("a commit");
  }

  /** The entry at path of the commit id, which fetch has had, or undefined. */
  find(id, path) {
    let at = { mode: "40000", id: this.root(id) };
    for (const name of path.split("/")) {
      if (at.mode !== "40000") return undefined;
      at = this.tree(at.id).find((e) => e.name === name);
      if (!at) return undefined;
    }
    return at;
  }

  blob(id) {
    const o = this.get(id);
    if (o?.type !== "blob") throw new Error("not a blob");
    return o.data;
  }
}
