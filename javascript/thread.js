// The Worker manyan runs in (worker.js), as each run of the executable is a
// process of its own: it neither blocks the caller nor outlives a signal.

const node = typeof process === "object" && process.versions?.node;
const NodeWorker = node ? (await import("node:worker_threads")).Worker : null;
const WORKER = new URL("./worker.js", import.meta.url);
const STACK_MB = 64; // evaluation nests 5000 deep before TLC's StackOverflowError, as natively

// Node 24's V8 can free compiled WebAssembly that another thread still uses, and
// the process segfaults (nodejs/node#66366): it frees none, in the whole process.
// MANYAN_WASM_CODE_GC=1 leaves the flag alone. Drop this once Node 24 has V8's
// fix.
if (node && node.startsWith("24.") && !process.env.MANYAN_WASM_CODE_GC) {
  (await import("node:v8")).setFlagsFromString("--no-wasm-code-gc");
}

let compiled;
export function compile() {
  compiled ??= (async () => {
    const url = new URL("./manyan.wasm", import.meta.url);
    const bytes = node ? await (await import("node:fs/promises")).readFile(url) : await (await fetch(url)).arrayBuffer();
    return WebAssembly.compile(bytes);
  })();
  return compiled;
}

// A Worker, and ask(message), which posts message and resolves to the
// Worker's answer; aborting signal rejects what is asked, as the Worker
// exiting or failing does.
export function spawn(signal) {
  const worker = node ? new NodeWorker(WORKER, { resourceLimits: { stackSizeMb: STACK_MB } }) : new Worker(WORKER, { type: "module" });
  const on = (event, fn) => (node ? worker.on(event, fn) : worker.addEventListener(event, (e) => fn(e.data ?? e)));
  let waiting = null;
  const settle = (fn, x) => { const w = waiting; waiting = null; w?.[fn](x); };
  signal?.addEventListener("abort", () => settle("reject", signal.reason), { once: true });
  on("message", (r) => (r.error ? settle("reject", new Error(r.error)) : settle("resolve", r)));
  on("error", (e) => settle("reject", e instanceof Error ? e : new Error(e.message ?? String(e))));
  if (node) worker.on("exit", (code) => settle("reject", new Error(`manyan: its worker exited with ${code}`)));
  const ask = (message) => new Promise((resolve, reject) => {
    signal?.throwIfAborted();
    waiting = { resolve, reject };
    worker.postMessage(message);
  });
  return { ask, terminate: () => worker.terminate() };
}
