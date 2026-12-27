// The tlasm commands alone, with no WebAssembly build: what the conformance
// suite runs (python3 tests/tlasm.py MANYAN --impl js).

import { tlasm } from "./tlasm.js";

const args = process.argv.slice(2);
const known = ["-add", "-remove", "-lock", "-sync"].includes(args[0]);
if (!known) process.stderr.write("usage: tlasm-cli.js -add | -remove | -lock | -sync ...\n");
process.exitCode = known ? await tlasm(args) : 255;
