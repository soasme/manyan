// One run of manyan in this thread: a fresh instance of the module, as each
// run of the executable is a new process, on files in memory.

import createManyan from "./manyan.mjs";
import { decode } from "./value.js";
import { CALLS } from "./ir.js";

const RESULT = "/result.json";   // outside /work, the files a run gives back

// A fresh instance of the module in a directory /work holding files, with
// stdin its standard input and what it prints pushed to output; it starts in
// dir of /work, as a run of the executable starts in a directory of its project.
async function instance(module, files, stdin, output, dir = "") {
  const input = new TextEncoder().encode(stdin);
  let at = 0;
  const m = await createManyan({
    noInitialRun: true,
    instantiateWasm: (imports, done) => { WebAssembly.instantiate(module, imports).then((i) => done(i, module)); return {}; },
    preRun: [(m) => m.FS.init(() => (at < input.length ? input[at++] : null), (c) => output.push(c), (c) => output.push(c))],
  });
  m.FS.mkdir("/work");
  const mkdirs = (path) => {
    const parts = path.split("/").filter(Boolean);
    for (let i = 1; i <= parts.length; i++) {
      const at = "/work/" + parts.slice(0, i).join("/");
      if (!m.FS.analyzePath(at).exists) m.FS.mkdir(at);
    }
  };
  for (const [path, data] of Object.entries(files)) {
    mkdirs(path.split("/").slice(0, -1).join("/"));
    m.FS.writeFile("/work/" + path, data);
  }
  mkdirs(dir);
  m.FS.chdir("/work/" + dir);
  return m;
}

const text = (output) => new TextDecoder().decode(new Uint8Array(output.splice(0).map((c) => c & 255)));

// manyan's tlasm commands are the first argument, before any option.
const TLASM_COMMAND = /^-(add|remove|lock|sync|test)$/;

export async function check(module, args, files, stdin, dir) {
  const output = [];
  const m = await instance(module, files, stdin, output, dir);
  let status;
  try {
    status = m.callMain(TLASM_COMMAND.test(args[0]) ? args : ["-result", RESULT, ...args]);
  } catch (e) {
    if (e instanceof RangeError) throw new Error("manyan: the thread's stack ran out, before TLC's would: " +
      "-stack 300 gives TLC's StackOverflowError where a browser's stack holds no more");
    if (e?.name !== "ExitStatus") throw e;
    status = e.status;
  }
  return { status, output: text(output), files: read(m.FS, "/work", ""),
           result: result(m.FS) };
}

// A model loaded to step (manyan.h's manyan_explore), with the command line
// args: its status, what loading printed, and ask(op, id, expr), which
// gives a step's JSON, op "initial", "next" or "eval", and what it printed.
export async function load(module, args, files) {
  const output = [];
  const m = await instance(module, files, "", output);
  const call = (f) => {
    try {
      return f();
    } catch (e) {
      if (e?.name !== "ExitStatus") throw e;
      return null;   /* manyan stopped, as it does where it cannot go on */
    }
  };
  const argv = m._malloc(4 * (args.length + 2));
  ["manyan", ...args].forEach((a, i) => m.HEAPU32[(argv >> 2) + i] = m.stringToNewUTF8(a));
  m.HEAPU32[(argv >> 2) + args.length + 1] = 0;
  const status = call(() => m._manyan_explore_args(args.length + 1, argv)) ?? 255;
  const ask = (op, id, expr) => {
    const answer = call(() => {
      if (op === "initial") return m._manyan_initial();
      if (op === "next") return m._manyan_next(id);
      const s = m.stringToNewUTF8(expr);
      try { return m._manyan_eval(id, s); } finally { m._free(s); }
    });
    return { answer: answer ? m.UTF8ToString(answer) : JSON.stringify({ error: "manyan stopped" }), output: text(output) };
  };
  return { status, output: text(output), ask };
}

// The calls of an IR (ir.js) made again in a fresh instance, and the model
// built checked with the command line args: as check gives, with the first
// error (first, as a Worker's error is its failure) and where.
export async function checkIR(module, calls, args) {
  const output = [];
  const m = await instance(module, {}, "", output);
  const heap = [];
  const alloc = (n) => (heap.push(m._malloc(Math.max(n, 1))), heap.at(-1));
  const str = (s) => (s == null ? 0 : (heap.push(m.stringToNewUTF8(s)), heap.at(-1)));
  const ir = m._manyan_ir_new(1);
  const made = [0];   // the node of each call, by its number in the IR
  const node = (h) => (!h ? 0 : Number.isInteger(h) && h > 0 && h < made.length ? made[h] : 0x7fffffff);
  for (const [name, given] of calls) {
    const codes = CALLS[name], c = [];
    const args = name === "path" ? [given[0].map((k) => (typeof k === "string" ? 0 : k)), given[0].map((k) => (typeof k === "string" ? k : null))] : [...given];
    if (name === "int" && BigInt.asIntN(64, BigInt(args[0] ?? 0)) !== BigInt(args[0] ?? 0)) {   /* past int64: its numeral, of any size */
      const v = BigInt(args[0]), n = m._manyan_ir_numeral(ir, str((v < 0n ? -v : v).toString())), p = alloc(4);
      m.HEAPU32[p >> 2] = n;
      made.push((v < 0n ? m._manyan_ir_call(ir, str("-."), 1, p) : n) >>> 0);
      continue;
    }
    if (name === "string") {   /* its UTF-8 bytes and their count, NUL among them */
      const bytes = new TextEncoder().encode(String(args[0] ?? "")), p = alloc(bytes.length);
      m.HEAPU8.set(bytes, p);
      made.push(m._manyan_ir_string(ir, p, bytes.length));
      continue;
    }
    for (const code of codes) {
      if (code === "z" && Array.isArray(args[0])) { c.push(args[0].length); continue; }
      const x = args.shift();
      if (code === "N" || code === "S") {
        const xs = Array.isArray(x) ? x : [], p = alloc(4 * xs.length);
        xs.forEach((k, i) => (m.HEAPU32[(p >> 2) + i] = code === "N" ? node(k) : str(k)));
        c.push(Array.isArray(x) ? p : 0);
      } else if (code === "s") c.push(str(x));
      else if (code === "e") c.push(node(x));
      else if (code === "I") c.push(BigInt(x ?? 0));
      else c.push(Number(x ?? 0));
    }
    made.push(m["_manyan_ir_" + name](ir, ...c) >>> 0);
  }
  const argv = ["manyan", "-result", RESULT, ...args, "IR"].map(str), p = alloc(4 * (argv.length + 1));
  argv.forEach((a, i) => (m.HEAPU32[(p >> 2) + i] = a));
  m.HEAPU32[(p >> 2) + argv.length] = 0;
  let status;
  try {
    status = m._manyan_check_ir_args(ir, argv.length, p);
  } catch (e) {
    if (e?.name !== "ExitStatus") throw e;
    status = e.status;
  }
  const error = m._manyan_error(), at = alloc(20);
  m._manyan_error_at(at);   /* ManyanLocation, returned through a pointer in wasm32's C */
  const [module_, line, col, endLine, endCol] = Array.from(m.HEAPU32.subarray(at >> 2, (at >> 2) + 5));
  return { status, output: text(output), result: result(m.FS), first: error ? m.UTF8ToString(error) : null,
           at: module_ ? { module: m.UTF8ToString(module_), line, col, endLine, endCol } : null };
}

// What the check found; null where none began, as for -version or a usage
// error, which leave the file empty.
function result(FS) {
  const text = FS.analyzePath(RESULT).exists ? FS.readFile(RESULT, { encoding: "utf8" }) : "";
  if (!text) return null;
  const r = JSON.parse(text);
  return { ...r, states: decode(r.states), actions: decode(r.actions) };
}

function read(FS, dir, prefix) {
  const files = {};
  for (const name of FS.readdir(dir)) {
    if (name === "." || name === "..") continue;
    const path = dir + "/" + name;
    if (FS.isDir(FS.stat(path).mode)) Object.assign(files, read(FS, path, prefix + name + "/"));
    else files[prefix + name] = FS.readFile(path);
  }
  return files;
}
