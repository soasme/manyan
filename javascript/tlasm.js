// The TLA+ spec manager, -add, -remove, -lock and -sync (docs/tlasm.md), with
// no git to run (#1432): manyan.c's tl_* functions, in their order and with
// their messages. Strings read from JSON, git and the command line are latin1,
// one char a byte, so that they sort and are written as manyan's are.

import { createHash } from "node:crypto";
import fs from "node:fs";
import { hasSsh, Repo } from "./git.js";
import { posix } from "node:path";
import { Die, ends, fileName, get, isLink, isObject, linkTo, locked, manifest, memberDir, moduleName, nearest, noLinks,
         packagePath, packageUrl, parseManifest, peek, put, read, realpath, save, str, strerror, symlinked, syncedAs,
         tables, text, bytes, tlDie, workspaceOf, workspaceRoot, write } from "./backend.js";

const ERROR = 255;
const say = (line) => process.stdout.write(Buffer.from(`${line}\n`, "latin1"));
const die = (message) => tlDie(text(message));   // message in latin1

/* ----------------------------------------------------------- repositories */

const repos = new Map();

function repo(url) {
  if (!url.startsWith("https://") && !url.startsWith("file://") && !hasSsh()) {
    const at = source(url.startsWith("ssh://") ? url.replace(/^(ssh:\/\/[^/]*?):\d*(?=\/|$)/, "$1") : url);
    die(`${url}: SSH needs an ssh program on PATH, or write it https://${at.replace(/\/{2,}/g, "/")}`);
  }
  if (!repos.has(url)) repos.set(url, new Repo(url));
  return repos.get(url);
}

async function reading(url, what) {
  try { return await what(repo(url)); } catch (e) {
    if (e instanceof Die) throw e;
    process.stderr.write(`${e.message}\n`);
    return die(`cannot read ${url}`);
  }
}

const tags = (url) => reading(url, (r) => r.tags());
const tagCommit = async (url, tag) => (await tags(url)).find(([name]) => name === tag)?.[1];

/** The regular file at path of commit, or null if there is none. */
async function blob(url, commit, path) {
  const r = await reading(url, async (r) => (await r.open(), r));
  let had;
  try { had = await r.fetch(commit); } catch (e) { process.stderr.write(`${e.message}\n`); }
  if (!had) die(`${url} has no commit ${commit}`);
  try {
    const found = r.find(commit, path);
    if (!found) return null;
    if (found.mode !== "100644" && found.mode !== "100755") die(`${path} of ${url} is not a regular file`);
    return r.blob(found.id).toString("latin1");
  } catch (e) {
    if (e instanceof Die) throw e;
    return die(`cannot read ${path} of ${url}`);
  }
}

/** The manifest at commit, or undefined. */
async function packageManifest(url, commit) {
  const s = await blob(url, commit, "tlasm.json");
  return s === null ? undefined : parseManifest(s, `tlasm.json of ${text(url)}`);
}

/* --------------------------------------------------------------- versions */

/** A version tag, v?N(.N(.N)?)?, as three numbers, or null. */
function version(s) {
  const m = /^v?(\d{1,18})(?:\.(\d{1,18})(?:\.(\d{1,18}))?)?$/.exec(s);
  return m && [1, 2, 3].map((i) => BigInt(m[i] ?? 0));
}

function compare(a, b) {
  for (let i = 0; i < 3; i++) if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
  return 0;
}

/** Whether v satisfies every comparator of range. */
function inRange(range, v) {
  let holds = true, lower = false;
  for (const word of range.split(" ")) {
    if (!word) continue;
    const op = /^[\^<>=]*/.exec(word)[0], x = version(word.slice(op.length));
    if (!x) die(`not a version range: "${range}"`);
    const c = compare(v, x);
    if (op === "^") {
      const up = [x[0] ? x[0] + 1n : 0n, x[0] ? 0n : x[1] + 1n, 0n];
      holds &&= c >= 0 && compare(v, up) < 0, lower = true;
    } else if (op === "") holds &&= !c, lower = true;
    else if (op === ">=") holds &&= c >= 0, lower = true;
    else if (op === "<") holds &&= c < 0;
    else die(`not a version range: "${range}"`);
  }
  if (!lower) die(`a version range needs a lower bound, ^, >= or a version: "${range}"`);
  return holds;
}

/* ----------------------------------------------------------- requirements */

/** The source a URL names, the same for its https, ssh and user@host: forms. */
function source(url) {
  const scheme = url.indexOf("://");
  let s = scheme >= 0 ? url.slice(scheme + 3) : url;
  if (url.startsWith("file:")) s = url;
  else if (/^[^/:@]*@/.test(s)) s = s.slice(s.indexOf("@") + 1);
  if (scheme < 0) s = s.replace(":", "/");
  s = s.replace(/\/+$/, "");
  return ends(s, ".git") ? s.slice(0, -4) : s;
}

const dashed = (s) => /(^|[/:@])-/.test(s);
/** An https://, ssh:// or user@host:path URL, or a file:// one from a file. */
const tlUrl = (url, local) => packageUrl(url) && (local || !url.startsWith("file://"));
const isName = (s) => /^[A-Za-z0-9][A-Za-z0-9_.-]*$/.test(s);

function checkName(name, by) {
  if (!isName(name)) die(`${by} requires a package of a bad name: ${name}`);
}

/** The member of w at the directory path, or -1. */
function memberAt(w, path) {
  const real = realpath(path);
  return real === null ? -1 : w.v.findIndex((m) => realpath(memberDir(w, m.rel)) === real);
}

/** The requirement of {"path": ...}, of the member from (-1: a package's). */
function pathDependency(w, from, name, d, by) {
  checkName(name, by);
  const path = str(d, "path");
  if (from < 0) die(`${by}: ${name}: a package from git cannot take one by path`);
  if (path === undefined || ["git", "tag", "commit"].some((k) => get(d, k) !== undefined)) die(`${by}: ${name} takes "path", with "version" if wanted`);
  if (!w.workspace) die(`${by}: ${name}: a path dependency needs a workspace that lists both`);
  const i = memberAt(w, `${memberDir(w, w.v[from].rel)}${text(path)}`);
  if (i < 0) die(`${by}: ${name}: ${path} is not a member of the workspace`);
  if (i === from) die(`${by}: ${name} is the package itself`);
  const { manifest: m } = w.v[i], rel = w.v[i].rel || ".", is = str(m, "name");
  if (is !== undefined && is !== name) die(`${by} requires ${name} of ${rel}, whose tlasm.json names it ${is}`);
  if (!i && is === undefined) die(`${by}: ${name}: the workspace's root needs a "name" to be a dependency`);
  const range = get(d, "version");
  if (range !== undefined) {
    const v = str(m, "version"), x = v !== undefined && version(v);
    if (typeof range !== "string") die(`${by}: ${name}: "version" is not a string`);
    if (!x || !inRange(range, x)) die(`${by} requires version ${range} of ${name}, which is ${v ?? "not given"}`);
  }
  const source = `path:${rel}`;
  return { member: i + 1, name, by, git: source, how: "path", spec: rel, files: get(d, "modules"), commit: source };
}

/** The requirement of dependency name, checked. */
function dependency(name, d, by, local) {
  const r = { name, by, git: str(d, "git"), files: get(d, "modules") };
  checkName(name, by);
  const hows = ["version", "tag", "commit"].filter((k) => get(d, k) !== undefined);
  r.how = hows[0], r.spec = str(d, hows[0]);
  if (r.git === undefined || hows.length !== 1 || r.spec === undefined) die(`${by}: ${name} takes "git" and one of "version", "tag" and "commit"`);
  if (!tlUrl(r.git, local)) die(`${by}: ${name}: not an https://, ssh:// or user@host:path URL: ${r.git}`);
  if (r.how === "tag" && (!r.spec || dashed(r.spec) || /[ \t\n:]/.test(r.spec))) die(`${by}: ${name}: not a tag: ${r.spec}`);
  if (r.how === "commit" && !/^([0-9a-f]{40}|[0-9a-f]{64})$/.test(r.spec)) die(`${by}: ${name}: not a commit's full name: ${r.spec}`);
  return r;
}

/** The requirements of from's table of this key, added to q. */
function require(q, own, key, by, local, w, from) {
  const deps = get(own, key);
  if (deps === undefined) return;
  if (!isObject(deps)) die(`${by}: "${key}" is not an object`);
  for (const [name, d] of deps.o)
    q.push(get(d, "path") !== undefined ? pathDependency(w, from, name, d, by) : dependency(name, d, by, local));
}

/** q's commit: a range's lowest version tag, a tag's or itself. */
async function take(q) {
  if (q.member) return;   // the working tree's
  if (q.how === "commit") q.commit = q.spec;
  else if (q.how === "tag") {
    q.commit = await tagCommit(q.git, q.spec);
    if (!q.commit) die(`${q.name}: no tag ${q.spec} in ${q.git}`);
    q.tag = q.spec;
    q.version = version(q.tag) ?? [0n, 0n, 0n];
  } else {
    for (const [tag, commit] of await tags(q.git)) {
      const v = version(tag);
      if (!v || !inRange(q.spec, v)) continue;
      let c = q.tag !== undefined ? compare(v, q.version) : -1;
      // of two tags of a version, the one with a v, then the first in byte order
      if (!c) c = (q.tag[0] === "v") - (tag[0] === "v") || (tag < q.tag ? -1 : tag > q.tag);
      if (c < 0) q.tag = tag, q.commit = commit, q.version = v;
    }
    if (q.tag === undefined) die(`${q.name}: no version tag of ${q.git} satisfies ${q.spec}`);
  }
}

function conflict(q, name) {
  die(`conflicting requirements for ${name}:` +
      q.filter((a) => a.name === name)
        .map((a) => (a.member ? `\n  ${a.by} requires the member ${a.spec}` : `\n  ${a.by} requires ${a.how} ${a.spec} of ${a.git}`)).join(""));
}

/** Whether a and b are the same JSON, in any order of keys. */
function same(a, b) {
  if (a === undefined || b === undefined) return false;
  if (a === null || typeof a !== "object") return a === b;
  if (b === null || typeof b !== "object") return false;
  if (Array.isArray(a)) return Array.isArray(b) && a.length === b.length && a.every((v, i) => same(v, b[i]));
  if (isObject(a)) return isObject(b) && a.o.length === b.o.length && a.o.every(([k, v]) => same(v, get(b, k)));
  return b.n !== undefined && Number(a.n) === Number(b.n);
}

/* ------------------------------------------------------------------ files */

const byName = (a, b) => (fileName(a) < fileName(b) ? -1 : fileName(a) > fileName(b) ? 1 : 0);

/** A module of p's, or another file of its "files". */
function addFile(p, path) {
  if (!packagePath(path) || (ends(path, ".tla") && !moduleName(fileName(path)))) die(`${p.name}: not a file's path: ${path}`);
  p.files.push(path);
}

const isFile = (path) => { try { return fs.lstatSync(path).isFile(); } catch { return false; } };

/** The names of the tree's regular files that are modules. */
const modulesOf = (entries) => entries.filter((e) => e.mode.startsWith("100") && ends(e.name, ".tla") && moduleName(e.name)).map((e) => e.name);

/** The files p gives: the dependency's "modules", its manifest's, or those of
 *  its modules/ directory or else its root. */
async function files(p, given) {
  const m = p.path !== undefined ? peek(p.dir) : await packageManifest(p.git, p.commit), others = get(m, "files");
  if (given === undefined) given = get(m, "modules");
  if (given !== undefined) {
    for (const path of Array.isArray(given) ? given : []) {
      if (typeof path !== "string" || !packagePath(path) || !moduleName(fileName(path))) die(`${p.name}: not a module's path: ${typeof path === "string" ? path : ""}`);
      addFile(p, path);
    }
  } else if (p.path !== undefined) {
    let sub = "modules/", names = [];
    try { names = fs.readdirSync(`${p.dir}modules`, { encoding: "latin1" }); } catch {
      sub = "";
      try { names = fs.readdirSync(p.dir || ".", { encoding: "latin1" }); } catch { /* none */ }
    }
    for (const name of names)
      if (ends(name, ".tla") && moduleName(name) && isFile(`${p.dir}${sub}${text(name)}`)) addFile(p, sub + name);
  } else {
    const r = repo(p.git);
    let dir = "modules/", entries;
    try {
      const sub = r.find(p.commit, "modules");
      if (sub?.mode !== "40000") dir = "";
      entries = r.tree(dir ? sub.id : r.root(p.commit));
    } catch { die(`cannot list ${p.git}`); }
    for (const name of modulesOf(entries)) addFile(p, dir + name);
  }
  if (!p.files.length) die(`${p.name}: ${p.git} gives no module: no "modules", and no .tla file in modules/ or its root`);
  // a package's other files come with it, whatever modules are taken
  const listed = Array.isArray(others) ? others
    : (typeof others === "string" && others) || (isObject(others) && others.o.length) ? [""] : [];
  for (let path of listed) {
    if (typeof path !== "string") path = "";
    if (!packagePath(path) || ends(path, ".tla")) die(`${p.name}: "files" lists what is not a module's: ${path}`);
    addFile(p, path);
  }
  p.files.sort(byName);
}

const digest = (latin) => createHash("sha256").update(latin, "latin1").digest("hex");

/** The standard's hash of p's files' text. */
const hashOf = (p) => `sha256:${digest(p.files.map((f, i) => `${digest(p.text[i])}  ${fileName(f)}\n`).join(""))}`;

async function readBlobs(p) {
  p.text = [];
  if (p.path !== undefined) {
    for (const f of p.files) {
      const at = `${p.dir}${text(f)}`, data = isFile(at) ? read(at) : null;
      if (data === null) die(`${p.name}: ${f} is not a file of ${p.path}`);
      p.text.push(data);
    }
    return;
  }
  for (const f of p.files) {
    const data = await blob(p.git, p.commit, f);
    if (data === null) die(`${p.name}: ${f} is not in ${p.git} at ${p.commit}`);
    p.text.push(data);
  }
}

/* ------------------------------------------------------------- resolution */

/** The packages the manifest's dependencies take (docs/tlasm.md, Resolution). */
async function resolve(w) {
  const q = [];
  let nroot = 0;
  // the root's and its members', dev ones too: no package's dev ones
  w.v.forEach((m, i) => {
    const by = i ? `member ${m.rel}` : "the project";
    require(q, m.manifest, "dependencies", by, true, w, i);
    require(q, m.manifest, "devDependencies", by, true, w, i);
    if (!i) nroot = q.length;
  });
  for (let i = 0; i < q.length; i++) {
    const a = q[i], before = q.slice(0, i);
    for (const b of before) if (b.name === a.name && source(b.git) !== source(a.git)) conflict(q, a.name);
    await take(a);
    if (before.some((b) => b.name === a.name && b.commit === a.commit) || a.member) continue;   // a member's are already in
    const m = await packageManifest(a.git, a.commit), name = str(m, "name");
    if (name !== undefined && name !== a.name) die(`${a.by} requires ${a.name} of ${a.git}, whose tlasm.json names it ${name}`);
    if (m) require(q, m, "dependencies", `${a.name} ${a.tag !== undefined ? a.tag.slice(0, 64) : a.commit.slice(0, 12)}`, a.git.startsWith("file://"), w, -1);
  }
  const ps = [];
  for (let i = 0; i < q.length; i++) {
    const name = q[i].name;
    if (q.findIndex((a) => a.name === name) !== i) continue;
    let pin, top, wanted;
    const all = q.map((a, k) => [a, k]).filter(([a]) => a.name === name);
    for (const [a, k] of all) {
      if (a.how !== "version") {
        if (pin && pin.commit !== a.commit) conflict(q, name);
        pin ??= a;
      } else if (!top || compare(a.version, top.version) > 0) top = a;
      if (a.files !== undefined && wanted === undefined) wanted = a.files;
      else if (a.files !== undefined && k >= nroot && !same(a.files, wanted) && !(i < nroot && q[i].files !== undefined)) conflict(q, name);
    }
    const s = pin ?? top;
    let tag = s.tag;
    // of the tags that pin the commit, one whatever the order
    if (pin) for (const [a] of all) if (a.how === "tag" && (tag === undefined || a.tag < tag)) tag = a.tag;
    const ranges = all.filter(([a]) => a.how === "version").map(([a]) => a);
    if (pin && top) {   // a version tag of the pinned commit that satisfies every range
      const named = tag;
      tag = undefined;
      if (pin.member) die(`cannot read ${pin.git}`);   // a path has no tags
      for (const [t, commit] of await tags(pin.git)) {
        const v = version(t);
        if (commit !== pin.commit || !v || (named !== undefined && named !== t)) continue;
        let holds = true;
        for (const a of ranges) holds &&= inRange(a.spec, v);
        if (holds) { tag = t; break; }
      }
      if (tag === undefined) conflict(q, name);
    } else if (top)
      for (const a of ranges) if (!inRange(a.spec, top.version)) conflict(q, name);
    const p = { name, git: s.git, commit: s.commit, tag, files: [] };
    if (s.member) {
      const m = w.v[s.member - 1];
      Object.assign(p, { path: s.spec, dir: memberDir(w, m.rel), version: str(m.manifest, "version") });
    }
    ps.push(p);
    await files(p, wanted);
  }
  return ps;
}

/* ----------------------------------------------------------- installation */

const isListed = (ps, file) => ps.some((p) => p.files.some((f) => text(fileName(f)) === file));

/** The .tla files of dir, in the file system's order. */
function modules(dir) {
  try { return fs.readdirSync(dir).filter((f) => ends(f, ".tla")); } catch { return []; }
}

function removeAt(path) {
  try {
    if (fs.lstatSync(path).isDirectory()) fs.rmdirSync(path);
    else fs.unlinkSync(path);
  } catch (e) {
    return e;
  }
  return null;
}

const staged = (path) => `${path}.tmp${process.pid}`;

/** Writes staged(path), of path's mode, which a failure removes. */
function stage(path, latin) {
  const tmp = staged(path);
  try {
    let mode;
    try { mode = fs.statSync(path).mode & 0o7777; } catch { /* new */ }
    fs.writeFileSync(tmp, latin, "latin1");
    if (mode !== undefined) fs.chmodSync(tmp, mode);
    return true;
  } catch {
    removeAt(tmp);
    return false;
  }
}

/** Makes staged(path) a link to target. */
function link(target, path) {
  removeAt(staged(path));
  try { fs.symlinkSync(target, staged(path), "file"); return true; } catch { return false; }
}

/** Makes dir's .tla files those of ps. A file the lock already pinned that had
 *  other contents, or one of no package, is told. All the new files are written
 *  before one replaces an old: a failed write changes none; nor does a
 *  directory named as a module that could not give way to the change. */
function install(dir, ps, old, current) {
  try { fs.mkdirSync(dir); } catch (e) { if (e.code !== "EEXIST") tlDie(`cannot make ${dir}`); }
  for (const file of modules(dir)) {
    const path = `${dir}/${file}`;
    let isDir = false;
    try { isDir = fs.lstatSync(path).isDirectory(); } catch { /* gone */ }
    if (!isDir) continue;
    if (isListed(ps, file)) tlDie(`cannot write ${path}: it is a directory`);
    const e = removeAt(path);   // an empty one goes
    if (e) tlDie(`cannot remove ${path}: ${strerror(e)}`);
    if (!isListed(old, file)) process.stdout.write(`tlasm: removed ${path}, which is not in tlasm.lock\n`);
  }
  const written = [];
  for (const p of ps)
    p.files.forEach((f, k) => {
      const path = `${dir}/${text(fileName(f))}`, target = p.path !== undefined ? linkTo(p, f) : null;
      if (target !== null && isLink(path, target)) return;
      const linked = symlinked(path), had = read(path), same = had === p.text[k];
      const copy = target !== null && noLinks(dir);
      if (same && !linked && (target === null || copy)) return;
      if (current && had !== null && !same) process.stdout.write(`tlasm: restored ${path}, which did not match tlasm.lock\n`);
      if (copy) say(`tlasm: copied tlasm_modules/${fileName(f)}, as this system makes no symlink: run manyan -sync after editing ${p.path}`);
      if (!(target !== null && !copy ? link(target, path) : stage(path, p.text[k]))) {
        written.forEach((w) => removeAt(staged(w)));
        tlDie(`cannot write ${path}`);
      }
      written.push(path);
    });
  for (const path of written)
    try { fs.renameSync(staged(path), path); } catch { tlDie(`cannot write ${path}`); }
  // other files are removed only as the old lock listed them
  for (const p of old)
    for (const f of p.files) {
      const file = text(fileName(f)), path = `${dir}/${file}`;
      if (ends(file, ".tla") || isListed(ps, file)) continue;
      const e = removeAt(path);
      if (e && e.code !== "ENOENT") tlDie(`cannot remove ${path}: ${strerror(e)}`);
    }
  for (const file of modules(dir)) {
    if (isListed(ps, file)) continue;
    const path = `${dir}/${file}`, e = removeAt(path);
    if (e) tlDie(`cannot remove ${path}: ${strerror(e)}`);
    if (current || !isListed(old, file)) process.stdout.write(`tlasm: removed ${path}, which is not in tlasm.lock\n`);
  }
}

/** A line of what a new lock adds or drops. */
function change(sign, p, other) {
  if (other.some((o) => o.name === p.name && o.commit === p.commit)) return;
  say(` ${sign} ${p.name} ${p.path ?? (p.tag !== undefined ? p.tag.slice(0, 64) : p.commit.slice(0, 12))}`);
}

/** The manifest's table of this key, empty if it has none. */
const table = (j, key) => { const t = get(j, key); return t === undefined ? { o: [] } : t; };

const saveJson = (path, j) => save(path, `${write(j)}\n`);

const plural = (n) => `${n} package${n === 1 ? "" : "s"}`;

/** A lock's "members": what each member requires, of those that require. */
function memberRequires(w) {
  const all = [];
  for (const { rel, manifest: m } of w.v.slice(1)) {
    const e = [["requires", get(m, "dependencies")], ["devRequires", get(m, "devDependencies")]].filter(([, t]) => t?.o?.length ?? t?.length);
    if (e.length) all.push([rel, { o: e }]);
  }
  return { o: all };
}

/** Whether lock is of the manifests' dependencies and devDependencies. */
function isCurrent(lock, w) {
  const own = w.v[0].manifest;
  return Number(get(lock, "tlasm")?.n) === (w.workspace ? 2 : 1) &&
    same(get(lock, "requires"), table(own, "dependencies")) && same(table(lock, "devRequires"), table(own, "devDependencies")) &&
    same(table(lock, "members"), memberRequires(w));
}

/** The "modules" the first requirement of name that has one gives. */
const givenOf = (w, name) => tables(w).map((t) => get(get(t, name), "modules")).find((f) => f !== undefined);

/** Whether the lock's members are as their directories now are. */
async function pathsCurrent(w, ps) {
  for (const p of ps) {
    if (p.path === undefined) continue;
    const m = w.v.find((m) => (m.rel || ".") === p.path);
    if (!m) return false;
    const name = str(m.manifest, "name");
    if ((name !== undefined && name !== p.name) || str(m.manifest, "version") !== p.version) return false;
    const q = { name: p.name, git: p.git, commit: p.commit, path: p.path, dir: p.dir, files: [] };
    await files(q, givenOf(w, p.name));
    if (q.files.length !== p.files.length || q.files.some((f, k) => f !== p.files[k])) return false;
    await readBlobs(q);
    if (hashOf(q) !== p.hash) return false;
  }
  return true;
}

/** docs/tlasm.md, Commands: writes the lock if it is not of the manifests'
 *  dependencies (never if frozen, an error if locked), then, to install, makes
 *  tlasm_modules match it; and the manifest own, to edited, if given. */
async function sync(w, edited, own, { installing, onlyLocked, frozen }) {
  const at = w.root, lockPath = `${at}tlasm.lock`, dir = `${at}tlasm_modules`;
  const s = manifest(lockPath), lock = s === null ? undefined : parseManifest(s, lockPath);
  const deps = table(w.v[0].manifest, "dependencies"), dev = table(w.v[0].manifest, "devDependencies");
  const old = locked(lock).map((p) => (p.path === undefined ? p : { ...p, dir: p.path === "." ? at : `${at}${text(p.path)}/` }));
  const current = !!lock && (frozen || (isCurrent(lock, w) && await pathsCurrent(w, old)));
  if (frozen && !lock) tlDie("there is no tlasm.lock; run manyan -lock");
  // a lock is committed as a manifest is: one it is installed from names a
  // file:// package only where the manifest has a file:// dependency, the one
  // way to reach one
  const local = tables(w).some((t) => isObject(t) && t.o.some(([, d]) => str(d, "git")?.startsWith("file://")));
  if (current && !local)
    for (const p of old) if (p.git.startsWith("file://")) die(`tlasm.lock: ${p.name} is a file:// package, which tlasm.json has no way to reach`);
  if (onlyLocked && !current) tlDie(lock ? "tlasm.lock is out of date with tlasm.json; run manyan -lock" : "there is no tlasm.lock; run manyan -lock");
  // -frozen is of the members as they are: a copy of one may be behind
  if (current && (!installing || (syncedAs(dir, old) && (!frozen || await pathsCurrent(w, old))))) {
    if (edited) saveJson(edited, own);
    say(installing ? `tlasm: ${plural(old.length)} up to date` : "tlasm: tlasm.lock is up to date");
    return;
  }
  const ps = current ? old : await resolve(w);
  for (let i = 0; i < ps.length; i++) {
    const p = ps[i];
    if (!current)
      for (const o of old)
        if (p.tag !== undefined && o.tag !== undefined && p.tag === o.tag && source(p.git) === source(o.git) && p.commit !== o.commit)
          die(`${p.name}: tag ${p.tag} of ${p.git} moved from ${o.commit} to ${p.commit}; to take it, delete tlasm.lock and run manyan -sync`);
    await readBlobs(p);
    const hash = hashOf(p);
    if (current && p.path !== undefined && hash !== p.hash) die(`${p.name}: the files of ${p.path} do not have tlasm.lock's hash ${p.hash}, but ${hash}`);
    if (current && hash !== p.hash) die(`${p.name}: the files of ${p.git} at ${p.commit} do not have tlasm.lock's hash ${p.hash}, but ${hash}`);
    p.hash = hash;
    // one file name each, on a file system that ignores case too
    const folded = (f) => fileName(f).replace(/[A-Z]/g, (c) => c.toLowerCase());
    for (let k = 0; k <= i; k++)
      p.files.forEach((f, a) => {
        for (const g of k < i ? ps[k].files : p.files.slice(0, a)) {
          if (folded(f) !== folded(g)) continue;
          if (k === i) die(`${p.name} gives ${fileName(f)} twice`);
          die(`${ps[k].name} and ${p.name} both give module file ${fileName(f)}`);
        }
      });
  }
  if (installing) install(dir, ps, old, current);
  if (!current) {
    const packages = ps.map((p) => {
      const from = p.path !== undefined ? [["path", p.path], ...(p.version !== undefined ? [["version", p.version]] : [])]
        : [["git", p.git], ["commit", p.commit], ...(p.tag !== undefined ? [["tag", p.tag]] : [])];
      return [p.name, { o: [...from, ["files", p.files], ["hash", p.hash]] }];
    });
    const members = memberRequires(w);
    saveJson(lockPath, { o: [["tlasm", { n: w.workspace ? "2" : "1" }], ["requires", deps], ...(isObject(dev) && dev.o.length ? [["devRequires", dev]] : []),
                             ...(members.o.length ? [["members", members]] : []), ["packages", { o: packages }]] });
  }
  if (edited) saveJson(edited, own);
  say(`tlasm: ${installing ? "installed" : "locked"} ${plural(ps.length)}`);
  if (!current) for (const o of old) change("-", o, ps);
  // what the lock gains, or all of a current one's, as it is installed
  for (const p of ps) change("+", p, current ? [] : old);
}

/* --------------------------------------------------------------- commands */

/** The dependency -add writes for url, at tag if given: a version tag's range,
 *  another tag, or a commit; and its name, the package's own or the URL's last
 *  part. */
async function newDependency(url, tag) {
  if (!tlUrl(url, true)) die(`not an https://, ssh://, file:// or user@host:path URL: ${url}`);
  const d = { o: [["git", url]] };
  let commit, found;
  if (tag !== undefined && /^([0-9a-f]{40}|[0-9a-f]{64})$/.test(tag)) commit = tag, tag = undefined;
  else if (tag !== undefined) {
    commit = await tagCommit(url, tag);
    if (!commit) die(`no tag ${tag} in ${url}`);
    found = tag;
  } else {
    let best;
    for (const [t, c] of await tags(url)) {
      const v = version(t);
      if (v && (!best || compare(v, best) > 0)) found = t, commit = c, best = v;
    }
  }
  if (!commit) {
    commit = await reading(url, (r) => r.head());
    if (!commit) die(`cannot read ${url}`);
  }
  if (found !== undefined && version(found)) {
    const digits = found.replace(/^v/, "");
    put(d, "version", `${digits.split(".").length > 2 ? "^" : ">="}${digits}`);
  } else if (found !== undefined) put(d, "tag", found);
  else put(d, "commit", commit);
  let name = str(await packageManifest(url, commit), "name");
  if (name === undefined) {
    let u = url.replace(/\/+$/, "");
    if (ends(u, ".git")) u = u.slice(0, -4);
    name = /[^/:]*$/.exec(u)[0];
  }
  return { d, name };
}

/** The dependency -add writes, from the member cur, for the member at the
 *  directory dir (latin1); and its name. */
function newPathDependency(w, cur, dir) {
  if (!w.workspace) die(`${dir}: a path dependency needs a workspace that lists both`);
  const i = memberAt(w, text(dir));
  if (i < 0) die(`${dir} is not a member of the workspace`);
  const { rel, manifest: m } = w.v[i];
  const name = str(m, "name") ?? (rel ? fileName(rel) : undefined);
  if (name === undefined) die(`${dir}: the workspace's root needs a "name" to be a dependency`);
  const d = { o: [["path", posix.relative(`/${w.v[cur].rel}`, `/${rel}`) || "."]] };
  const v = str(m, "version");
  if (v !== undefined && version(v)) {
    const digits = v.replace(/^v/, "");
    put(d, "version", `${digits.split(".").length > 2 ? "^" : ">="}${digits}`);
  }
  return { d, name };
}

async function command(args) {
  const [verb, first] = args;
  const add = verb === "-add", removing = verb === "-remove", syncing = verb === "-sync";
  const toDev = add && args.length === 3 && first === "-dev";
  const flag = !add && !removing && args.length === 2;
  const onlyLocked = flag && first === "-locked", frozen = flag && syncing && first === "-frozen";
  if (args.length !== 1 + (add || removing) + (onlyLocked || frozen) + toDev) {
    process.stderr.write("usage: manyan -add [-dev] URL[@TAG] | DIR | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test\n");
    return ERROR;
  }
  let here = nearest("");
  if (here === null && !add) tlDie("no tlasm.json here or above");
  here ??= "";
  const at = workspaceRoot(here, peek), path = `${here}tlasm.json`;
  const w = workspaceOf(at, peek(at) ?? parseManifest('{"tlasm": 1}', path));
  const cur = memberAt(w, here);
  if (cur < 0) tlDie(`${path}: not a member of the workspace above it`);
  const own = w.v[cur].manifest;
  if (get(own, "dependencies") === undefined) put(own, "dependencies", { o: [] });
  const deps = get(own, "dependencies");
  if (!isObject(deps)) tlDie(`${path}: "dependencies" is not an object`);
  if (toDev && get(own, "devDependencies") === undefined) put(own, "devDependencies", { o: [] });
  const dev = get(own, "devDependencies");
  if (dev !== undefined && !isObject(dev)) tlDie(`${path}: "devDependencies" is not an object`);
  if (add) {
    const into = toDev ? dev : deps;
    // an @ past the URL's host starts the tag
    const given = bytes(args[toDev ? 2 : 1]);
    let url = given, tag;
    // a directory, written as one, is a member to take by path
    const dir = /^(\/|\.\.?($|\/))/.test(given);
    const scheme = url.indexOf("://");
    const past = scheme >= 0 ? url.indexOf("/", scheme + 3) : url.indexOf(":");
    const sign = past < 0 ? -1 : url.indexOf("@", past);
    if (sign >= 0 && !dir) tag = url.slice(sign + 1), url = url.slice(0, sign);
    const { d, name } = dir ? newPathDependency(w, cur, given) : await newDependency(url, tag);
    if (dir && Number(get(own, "tlasm").n) !== 2) put(own, "tlasm", { n: "2" });
    const kept = get(get(into, name), "modules");
    if (kept !== undefined) put(d, "modules", kept);
    put(into, name, d);
  } else if (removing) {
    const name = bytes(first);
    const from = [deps, dev].find((t) => t?.o.some(([k]) => k === name));
    if (!from) tlDie(`${path}: no dependency ${first}`);
    from.o.splice(from.o.findIndex(([k]) => k === name), 1);
  }
  for (const [name] of dev?.o ?? [])
    if (get(deps, name) !== undefined) tlDie(`${path}: ${text(name)} is in both "dependencies" and "devDependencies"`);
  await sync(w, add || removing ? path : null, own, { installing: verb !== "-lock", onlyLocked, frozen });
  return 0;
}

/** manyan's command line args, args[0] one of -add, -remove, -lock and -sync:
 *  its exit status. */
export async function tlasm(args) {
  // a write past the file size limit fails, and is told, as a full disk's does
  const ignore = () => {};
  if (process.platform !== "win32") process.on("SIGXFSZ", ignore);
  try {
    return await command(args);
  } catch (e) {
    process.stderr.write(`${e instanceof Die ? e.message : `tlasm: ${e.message}`}\n`);
    return ERROR;
  } finally {
    process.off("SIGXFSZ", ignore);
  }
}
