// The Worker of a run (index.js) or of an IR's check (ir.js): runs manyan
// once and posts what it gave; or, of a Model (mbt.js), loads it, then
// answers each step asked of it.

import { check, checkIR, load } from "./engine.js";

const node = typeof process === "object" && process.versions?.node;
const port = node ? (await import("node:worker_threads")).parentPort : self;
const listen = node ? (fn) => port.on("message", fn) : (fn) => port.addEventListener("message", (e) => fn(e.data));

let model;
listen(async ({ module, args, files, stdin, dir, explore, op, id, expr, ir }) => {
  try {
    if (op) port.postMessage(model.ask(op, id, expr));
    else if (ir) port.postMessage(await checkIR(module, ir, args));
    else if (explore) {
      model = await load(module, args, files);
      port.postMessage({ status: model.status, output: model.output });
    } else {
      const result = await check(module, args, files, stdin, dir);
      port.postMessage(result, Object.values(result.files).map((f) => f.buffer));
    }
  } catch (e) {
    port.postMessage({ error: e?.message ?? String(e) });
  }
});
