#!/usr/bin/env node
// manyan on the command line, run by the WebAssembly build: the files of the
// current directory in, its standard input, what it wrote back out. Where a
// project's tlasm.json is above it, the manifest and tlasm_modules of each
// directory above that has one go in too, as the native build looks for them.
// The conformance suite runs it as an engine (make test-javascript).

import { existsSync, readdirSync, readFileSync, statSync, writeFileSync, mkdirSync } from "node:fs";
import * as nodePath from "node:path";
import { dirname, join } from "node:path";
import { run } from "./index.js";
import { slash } from "./paths.js";

// The path from top, with the / that engine.js splits on.
const from = (top, path) => slash(nodePath, top, path);

// The files under dir, by path from the top; a link is followed where follow is set.
function walk(dir, top, files = {}, follow = false) {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const path = join(dir, entry.name);
    const kind = follow && entry.isSymbolicLink() ? statSync(path, { throwIfNoEntry: false }) : entry;
    if (kind?.isDirectory()) walk(path, top, files, follow);
    else if (kind?.isFile()) files[from(top, path)] = readFileSync(path);
  }
  return files;
}

function input() {   // read to its end first
  if (process.stdin.isTTY) return "";
  try { return readFileSync(0, "utf8"); } catch { return ""; }   // a terminal's, non-blocking
}

const here = process.cwd();
const projects = [];   // the directories from here up that have a tlasm.json
for (let d = here, up; ; d = up) {
  if (existsSync(join(d, "tlasm.json"))) projects.push(d);
  if ((up = dirname(d)) === d) break;
}
const top = projects.at(-1) ?? here, dir = from(top, here);

const given = walk(here, top), stdin = input();
for (const p of projects) {
  given[from(top, join(p, "tlasm.json"))] = readFileSync(join(p, "tlasm.json"));
  if (existsSync(join(p, "tlasm_modules"))) walk(join(p, "tlasm_modules"), top, given, true);
}
const { status, output, files } = await run(process.argv.slice(2), { files: given, stdin, dir });
process.stdout.write(output);
for (const [path, data] of Object.entries(files))
  if (!given[path] || Buffer.compare(given[path], data)) {
    mkdirSync(dirname(join(top, path)), { recursive: true });
    writeFileSync(join(top, path), data);
  }
process.exitCode = status;
