// One run of manyan in this thread: a fresh instance of the module, as each
// run of the executable is a new process, on files in memory.

import createManyan from "./manyan.mjs";
import { decode } from "./value.js";

const RESULT = "/result.json";   // outside /work, the files a run gives back

// A fresh instance of the module in a directory /work holding files, with
// stdin its standard input and what it prints pushed to output.
async function instance(module, files, stdin, output) {
  const input = new TextEncoder().encode(stdin);
  let at = 0;
  const m = await createManyan({
    noInitialRun: true,
    instantiateWasm: (imports, done) => { WebAssembly.instantiate(module, imports).then((i) => done(i, module)); return {}; },
    preRun: [(m) => m.FS.init(() => (at < input.length ? input[at++] : null), (c) => output.push(c), (c) => output.push(c))],
  });
  m.FS.mkdir("/work");
  for (const [path, data] of Object.entries(files)) {
    const parts = path.split("/");
    for (let i = 1; i < parts.length; i++) {
      const dir = "/work/" + parts.slice(0, i).join("/");
      if (!m.FS.analyzePath(dir).exists) m.FS.mkdir(dir);
    }
    m.FS.writeFile("/work/" + path, data);
  }
  m.FS.chdir("/work");
  return m;
}

const text = (output) => new TextDecoder().decode(new Uint8Array(output.splice(0).map((c) => c & 255)));

export async function check(module, args, files, stdin) {
  const output = [];
  const m = await instance(module, files, stdin, output);
  let status;
  try {
    status = m.callMain(["-result", RESULT, ...args]);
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
