// Manyan compiled to WebAssembly: the same program as the manyan executable,
// run on files given in memory. Each run has a Worker of its own, as each run
// of the executable is a process, so it neither blocks the caller nor
// outlives a signal. WebAssembly cannot fork: it checks with one worker,
// which prints what any number print.

import { compile, spawn } from "./thread.js";

export { Model, Mismatch, replay, toItf, fromItf } from "./mbt.js";
export { IR } from "./ir.js";

/**
 * Run manyan with the command line `args` in a directory holding `files`,
 * an object of paths to text or bytes, with the text `stdin` as its standard
 * input; it starts in `dir` of that directory, as a project's own starts
 * below its root. Resolves to the exit status, what it printed to standard
 * output and error in order, and the directory's files afterwards, those it
 * wrote among them. Aborting `signal` stops it and rejects.
 */
export async function run(args, { files = {}, stdin = "", dir = "", signal } = {}) {
  const module = await compile();
  signal?.throwIfAborted();
  const worker = spawn(signal);
  try {
    return await worker.ask({ module, args, files, stdin, dir });
  } finally {
    worker.terminate();
  }
}
