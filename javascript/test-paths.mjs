// The keys cli.js gives the build are paths with /, as engine.js splits them,
// where Windows' path.relative gives \. No WebAssembly build needed, so it runs
// on Linux with node:path's win32. `make test-javascript` runs it.
import assert from "node:assert/strict";
import { win32, posix } from "node:path";
import { slash } from "./paths.js";

const test = (name, cond) => { cond(); console.log(`PASS ${name}`); };
const top = "C:\\proj", here = "C:\\proj\\specs\\deep";
const keys = [here + "\\FSE.tla", top + "\\tlasm.json", top + "\\tlasm_modules\\CommunityModules\\Json.tla"].map((p) => slash(win32, top, p));
const dir = slash(win32, top, here);

test("win32 paths give / keys and dir", () => {
  assert.deepEqual(keys, ["specs/deep/FSE.tla", "tlasm.json", "tlasm_modules/CommunityModules/Json.tla"]);
  assert.equal(dir, "specs/deep");
  assert.equal(slash(win32, top, top), "");
});
test("the spec is in dir, and tlasm_modules is a directory at the top", () => {
  const dirs = new Set(keys.flatMap((k) => k.split("/").slice(0, -1).map((_, i, a) => a.slice(0, i + 1).join("/"))));   // as engine.js's mkdirs
  assert.ok(keys.includes(dir + "/FSE.tla"));
  assert.ok(dirs.has(dir) && dirs.has("tlasm_modules"));
});
test("posix paths are as they were", () => assert.equal(slash(posix, "/p", "/p/a/b.tla"), "a/b.tla"));
