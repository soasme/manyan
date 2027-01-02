#!/usr/bin/env node
// Runs the manyan release binary of this platform's package, with the
// arguments, streams, exit status and signals passed through.
import { spawn } from "node:child_process";
import { chmodSync } from "node:fs";
import { constants } from "node:os";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
const { arch, platform } = process;
// Windows on ARM runs the x86_64 build, emulated, as the release ships it.
const name = `@soasme/manyan-cli-${platform}-${platform === "win32" && arch === "arm64" ? "x64" : arch}`;
let exe;
try {
  exe = require.resolve(`${name}/bin/manyan${platform === "win32" ? ".exe" : ""}`);
} catch {
  const { version } = require("./package.json");
  console.error(`manyan: ${name} is not installed, and it is the package of ${platform} ${arch}.\n` +
    `Install it with: npm install ${name}@${version}\n` +
    `(npm skips it under --no-optional or --omit=optional; linux, macOS and Windows on x64 and arm64 have one.)`);
  process.exit(1);
}
if (platform !== "win32") {
  try { chmodSync(exe, 0o755); } catch { /* another user's install: as packed */ }
}

const child = spawn(exe, process.argv.slice(2), { stdio: "inherit" });
// A terminal's Ctrl-C reaches both; one sent to this process is passed on.
const signals = ["SIGINT", "SIGTERM", "SIGHUP"];
for (const signal of signals) process.on(signal, () => child.kill(signal));
child.on("error", (error) => {
  console.error(`manyan: cannot run ${exe}: ${error.message}`);
  process.exit(1);
});
child.on("exit", (status, signal) => {
  if (!signal) process.exit(status);
  for (const s of signals) process.removeAllListeners(s);
  process.kill(process.pid, signal);
  setTimeout(() => process.exit(128 + constants.signals[signal]), 1000);
});
