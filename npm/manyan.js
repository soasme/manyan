#!/usr/bin/env node
// Runs the manyan release binary for this platform, which the package carries,
// with the arguments, streams, exit status and signals passed through.
import { spawn } from "node:child_process";
import { chmodSync } from "node:fs";
import { constants } from "node:os";
import { fileURLToPath } from "node:url";

const builds = {
  "linux x64": "linux-x86_64",
  "linux arm64": "linux-arm64",
  "darwin x64": "macos-x86_64",
  "darwin arm64": "macos-arm64",
  "win32 x64": "windows-x86_64",
  "win32 arm64": "windows-x86_64",   // emulated, as the release ships it
};
const build = builds[`${process.platform} ${process.arch}`];
if (!build) {
  console.error(`manyan: no build for ${process.platform} ${process.arch}`);
  process.exit(1);
}
const exe = fileURLToPath(new URL(`bin/${build}/manyan${process.platform === "win32" ? ".exe" : ""}`, import.meta.url));
if (process.platform !== "win32") {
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
