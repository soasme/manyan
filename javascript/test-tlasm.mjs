// The npm package reads the tlasm.json and tlasm_modules/ that the native build
// installed: CommunityModules and React.tla, from GitHub, as the e2e probe adds
// them, then FSE, Fn and MissedUpdate checked as pip's manyan checks them.
// `MANYAN=../manyan node test-tlasm.mjs`; `make test-javascript` runs it.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const manyan = process.env.MANYAN, cli = new URL("./cli.js", import.meta.url).pathname;
assert.ok(manyan, "MANYAN is the native manyan");
const specs = new URL("../tests/tlasm-npm/", import.meta.url).pathname;
const project = mkdtempSync(join(tmpdir(), "tlasm-npm-"));
const sh = (command, args, cwd = project) => spawnSync(command, args, { cwd, encoding: "utf8" });
const test = (name, cond) => { cond(); console.log(`PASS ${name}`); };

try {
  cpSync(specs, project, { recursive: true });
  for (const url of ["https://github.com/tlaplus/CommunityModules@202612160103", "https://github.com/soasme/React.tla@v0.4.0"]) {
    const add = sh(manyan, ["-add", url]);
    assert.equal(add.status, 0, add.stdout + add.stderr);
  }
  const wasm = (spec, cwd) => sh("node", [cli, spec], cwd).status;
  test("FSE, Fn and MissedUpdate as the native build checks them", () =>
    assert.deepEqual(["FSE", "Fn", "MissedUpdate"].map((s) => [wasm(s), sh(manyan, [s]).status]), [[0, 0], [0, 0], [12, 12]]));
  test("a spec below the project's tlasm.json", () => {
    mkdirSync(join(project, "specs"));
    cpSync(join(specs, "FSE.tla"), join(project, "specs/FSE.tla")), cpSync(join(specs, "FSE.cfg"), join(project, "specs/FSE.cfg"));
    assert.equal(wasm("FSE", join(project, "specs")), 0);
  });
  test("-add, -remove, -lock, -sync and -test are refused, as a usage error is", () => {
    for (const command of ["-add", "-remove", "-lock", "-sync", "-test"]) {
      const r = sh("node", [cli, command]);
      assert.equal(r.status, 255, command);
      assert.match(r.stdout + r.stderr, /pip install manyan/, command);
    }
  });
  test("without tlasm_modules the modules are not found", () => {
    rmSync(join(project, "tlasm_modules"), { recursive: true });
    assert.equal(wasm("FSE"), 150);
  });
} finally {
  rmSync(project, { recursive: true, force: true });
}
