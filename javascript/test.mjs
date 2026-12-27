// The result run() gives beside the output: what the check found, as values.
// `make test-javascript` runs it.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { run, IR, Model, Mismatch, replay, toItf, fromItf } from "./index.js";

const example = (name) => readFileSync(new URL(`../examples/${name}`, import.meta.url), "utf8");
const spec = (name, body, cfg) => ({ [`${name}.tla`]: `---- MODULE ${name} ----\n${body}\n====\n`, [`${name}.cfg`]: cfg });
const test = async (name, args, files, check) => {
  const r = await run(args, { files });
  try { check(r.result, r); } catch (e) { e.message = `${name}: ${e.message}\n${r.output}`; throw e; }
  console.log(`PASS ${name}`);
};

await test("an invariant", ["DieHard"], { "DieHard.tla": example("DieHard.tla"), "DieHard.cfg": example("DieHard.cfg") }, (r, { status }) => {
  assert.equal(status, 12);
  assert.deepEqual(r.violated, ["NotSolved"]);
  assert.equal(r.states.length, 7);
  assert.deepEqual(r.states[0], { big: 0, small: 0 });
  assert.deepEqual(r.states.at(-1), { big: 4, small: 3 });
  assert.equal(r.actions.length, 7);
  assert.equal(r.actions[0].name, "Init");
  assert.equal(r.actions[1].name, "Next");
  assert.deepEqual(r.actions[1].location, { beginLine: 9, beginColumn: 12, endLine: 9, endColumn: 37, module: "DieHard" });
  assert.equal(r.loop, 0);
  assert.deepEqual([r.generated, r.distinct, r.left, r.depth], [73, 14, 1, 7]);
});

await test("values", ["V"], spec("V", `EXTENDS Naturals
CONSTANT M
VARIABLE t, r, f, s, m, g
Init == t = <<1, "a", TRUE>> /\\ r = [a |-> {1, 2}, tla |-> "M"] /\\ f = [i \\in {0, 1} |-> i = 0] /\\ s = {} /\\ m = M
  /\\ g = [k \\in {"a b", "#tla"} |-> 0]
Next == UNCHANGED <<t, r, f, s, m, g>>
Inv == s # {}`, "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n"), (r) => {
  assert.deepEqual(r.violated, ["Inv"]);
  assert.deepEqual(r.states, [{
    t: [1, "a", true], r: { a: new Set([1, 2]), tla: "M" }, f: new Map([[0, true], [1, false]]), s: new Set(),
    m: { "#tla": "M" }, g: new Map([["#tla", 0], ["a b", 0]]),
  }]);
  assert.deepEqual(r.actions.map((a) => a.name), ["Init"]);
});

const cycle = (property, fair) => spec("L", `EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\\ [][Next]_x${fair ? " /\\ WF_x(Next)" : ""}
P == ${property}`, "SPECIFICATION Spec\nPROPERTY P\n");

await test("a lasso", ["L"], cycle("<>(x = 5)", true), (r, { status }) => {
  assert.equal(status, 13);
  assert.deepEqual(r.violated, ["P"]);
  assert.deepEqual(r.states, [{ x: 0 }, { x: 1 }, { x: 2 }]);
  assert.equal(r.loop, 1);
  assert.deepEqual(r.actions.map((a) => a.name), ["Init", "Next", "Next", "Next"]);
});

await test("stuttering", ["L"], cycle("<>(x = 1)", false), (r) => {
  assert.deepEqual(r.states, [{ x: 0 }]);
  assert.equal(r.loop, 1);
  assert.equal(r.actions.length, 2);
});

await test("no error", ["L"], cycle("[](x < 3)", true), (r, { status }) => {
  assert.equal(status, 0);
  assert.deepEqual([r.states, r.actions, r.loop, r.violated], [[], [], 0, []]);
  assert.deepEqual([r.generated, r.distinct, r.left, r.depth], [4, 3, 0, 3]);
});

const simulated = spec("S", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2",
  "INIT Init\nNEXT Next\nINVARIANT Inv\n");
await test("a simulation", ["-simulate", "-seed", "1", "S"], simulated, (r, { status }) => {
  assert.equal(status, 12);
  assert.deepEqual(r.states, [{ x: 0 }, { x: 1 }, { x: 2 }]);
  assert.equal(r.generated, 3);
  assert.deepEqual([r.distinct, r.left, r.depth], [null, null, null]);
});

await test("a simulation with no error", ["-simulate", "num=2", "-depth", "3", "L"], cycle("[](x < 3)", true), (r) => {
  assert.deepEqual([r.states, r.generated], [[], 7]);   /* as TLC's closing report */
});

await test("a parse error", ["P"], spec("P", "VARIABLE", "INIT Init\n"), (r, { status }) => {
  assert.equal(status, 150);
  assert.deepEqual([r.states, r.violated, r.generated], [[], [], null]);
});

await test("-version", ["-version"], {}, (r, { output }) => {
  assert.equal(r, null);
  assert.match(output, /^manyan version /);
});

await test("a usage error", ["-workers"], {}, (r) => {
  assert.equal(r, null);
});

// -allow-io reads and writes the files given; IOExec cannot run a process.
const io = (init) => ({ ...spec("IO", `EXTENDS Json, IOUtils\nVARIABLE x\nInit == x = ${init}\nNext == x' = x`, "INIT Init\nNEXT Next\n"),
  "IOUtils.tla": "---- MODULE IOUtils ----\nIOExec(cmd) == [exitValue |-> 0, stdout |-> \"\", stderr |-> \"\"]\n====\n",
  "d.json": '{"a": 1}' });
await test("io only with -allow-io", ["IO"], io('JsonDeserialize("d.json")'), (r, { status, output }) => {
  assert.equal(status, 75);
  assert.match(output, /only with -allow-io/);
});
await test("-allow-io", ["-allow-io", "IO"], io('JsonDeserialize("d.json") /\\ JsonSerialize("out.json", <<x>>)'), (r, { status, files }) => {
  assert.deepEqual([status, r.distinct], [0, 1]);
  assert.equal(JSON.parse(new TextDecoder().decode(files["out.json"]))[0].a, 1);
});
await test("IOExec", ["-allow-io", "IO"], io('IOExec(<<"ls">>)'), (r, { status, output }) => {
  assert.equal(status, 75);
  assert.match(output, /Cannot run program "ls"/);
});
const loaded = await Model.load(["-allow-io", "IO"], { files: io('JsonDeserialize("d.json")') });
try {
  assert.deepEqual((await loaded.initial()).map((s) => s.state), [{ x: { a: 1 } }]);
} finally {
  loaded.close();
}
console.log("PASS a model with -allow-io");

const endless = spec("G", `EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == (x' = x + 1 /\\ y' = y) \\/ (y' = y + 1 /\\ x' = x)`, "INIT Init\nNEXT Next\n");

for (const [option, limit, code] of [["-timeout", "0.5", 124], ["-memory", "100M", 125]])
  await test(option, [option, limit, "G"], endless, (r, { status, output }) => {
    assert.equal(status, code);
    assert.ok(!output.includes("No error"));
    assert.deepEqual([r.states, r.violated], [[], []]);
    assert.ok(r.distinct > 1000 && r.left > 0);
  });

const slow = await Model.load(["-timeout", "0.5", "G"], { files: endless });
try {
  const [init] = await slow.initial();
  await assert.rejects(slow.eval(init, "\\A i, j \\in 1..100000 : i + j > x"), /exit 124/);
  console.log("PASS a step past -timeout");
} finally {
  slow.close();
}

// Model-based testing (mbt.js): a spec of a queue, and a system it models.
const queue = spec("Q", `EXTENDS Naturals, Sequences
VARIABLES q, got
Init == q = <<>> /\\ got = {}
Send(v) == Len(q) < 2 /\\ q' = Append(q, v) /\\ UNCHANGED got
Recv == q /= <<>> /\\ q' = Tail(q) /\\ got' = got \\cup {Head(q)}
Next == (\\E v \\in 1..2 : Send(v)) \\/ Recv`, "INIT Init\nNEXT Next\n");

class Queue {   // with bug, Recv loses what it takes
  constructor(bug = false) { this.bug = bug; }
  init() { this.q = []; this.got = new Set(); }
  Send({ v }) { this.q.push(v); }
  Recv() { const x = this.q.shift(); if (!this.bug) this.got.add(x); }
  state() { return { q: this.q, got: this.got }; }
}

const model = await Model.load(["Q"], { files: queue });
try {
  const [init] = await model.initial();
  assert.deepEqual([init.state, init.action], [{ q: [], got: new Set() }, null]);
  const nexts = await model.next(init);
  assert.deepEqual(nexts.map((s) => [s.action, s.parameters, s.state.q]), [["Send", { v: 1 }, [1]], ["Send", { v: 2 }, [2]]]);
  assert.equal(await model.eval(nexts[0], "Len(q) + 1"), 2);
  await assert.rejects(model.eval(nexts[0], "nope"), /Parsing or semantic analysis failed for nope/);
  console.log("PASS a model's steps");

  const [b] = await model.sample("2 \\in got");
  assert.deepEqual(b.map((s) => s.action), [null, "Send", "Recv"]);
  assert.deepEqual(b.at(-1).state.got, new Set([2]));
  assert.equal((await model.sample((s) => s.state.q.length === 2, { n: 4 })).length, 4);
  assert.deepEqual(await model.sample("got = {1, 2}", { depth: 3 }), []);
  console.log("PASS sample");

  for (const behavior of await model.simulate({ n: 5, depth: 6, seed: 1 })) {
    await replay(behavior, new Queue());
    assert.deepEqual(fromItf(JSON.parse(JSON.stringify(toItf(behavior)))), behavior.map((s) => ({ ...s, id: -1, violated: [] })));
  }
  const [lost] = await model.sample("1 \\in got");
  await assert.rejects(replay(lost, new Queue(true)), Mismatch);
  console.log("PASS replay and ITF");

  assert.equal((await model.walk(new Queue(), { depth: 8, seed: 3 })).length, 8);
  await assert.rejects((async () => { for (let seed = 0; seed < 20; seed++) await model.walk(new Queue(true), { depth: 8, seed }); })(), Mismatch);
  console.log("PASS walk");
} finally {
  model.close();
}
await assert.rejects(Model.load(["-version"]), /the model does not load \(exit 255\)/);
console.log("PASS a model that does not load");

// The IR: a model built in memory checked as its text is, an error where
// the builder located it, and a misuse failing with the first.
const counter = (fail) => {
  const ir = new IR();
  ir.module("Counter");
  ir.extends("Naturals");
  ir.add(ir.variable("x"), 0);
  ir.add(ir.define("Init", [], ir.op(ir.EQ, [ir.name("x"), ir.int(0)])), 0);
  ir.add(ir.define("Next", [], ir.op(ir.EQ, [ir.op(ir.PRIME, [ir.name("x")]), ir.call("+", [ir.name("x"), ir.int(1)])])), 0);
  ir.add(ir.define("Inv", [], ir.call("<", [ir.name("x"), ir.int(3)])), 0);
  if (fail) {
    ir.locate(7, 8, 7, 14);
    ir.add(ir.assume(null, ir.op(ir.EQ, [ir.call("\\div", [ir.int(1), ir.int(0)]), ir.int(0)])), 0);
  }
  ir.model(ir.INIT, "Init"), ir.model(ir.NEXT, "Next"), ir.model(ir.INVARIANT, "Inv");
  return ir;
};
{
  const text = await run(["-noTE", "Counter"], { files: spec("Counter", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3", "INIT Init\nNEXT Next\nINVARIANT Inv\n") });
  const r = await counter(false).check();
  const where = /line \d+, col \d+ to line \d+, col \d+/g, untimed = (s) => s.replace(where, "").replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d|[\d,]+ d?s\/min|\d+ms/g, "T");
  assert.equal(r.status, 12);
  assert.equal(untimed(r.output), untimed(text.output));
  assert.deepEqual(r.result.states, text.result.states);
  assert.deepEqual(r.result.violated, ["Inv"]);
  assert.match(r.error, /^Invariant Inv is violated\./);
  assert.equal((await counter(false).check(["-inv", "x < 2"])).result.states.length, 3);
  console.log("PASS an IR's check");
  const e = await counter(true).check();
  assert.equal(e.status, 10);
  assert.deepEqual(e.at, { module: "Counter", line: 7, col: 8, endLine: 7, endCol: 14 });
  assert.match(e.error, /The second argument of \\div is 0\./);
  console.log("PASS an IR's error, where the builder located it");
  const bad = new IR();
  bad.module("M");
  const one = bad.int(1);
  bad.op(bad.EQ, [one, one]);
  const m = await bad.check();
  assert.equal(m.status, 255);
  assert.match(m.error, /a part already/);
  console.log("PASS an IR misused");
  for (const [v, inv] of [[2n ** 70n, ">"], [-(2n ** 70n), "<"]]) {   // past int64: its numeral, never truncated (#294)
    const big = new IR();
    big.module("Big");
    big.extends("Integers");
    big.add(big.variable("x"), 0);
    big.add(big.define("Init", [], big.op(big.EQ, [big.name("x"), big.int(v)])), 0);
    big.add(big.define("Next", [], big.op(big.EQ, [big.op(big.PRIME, [big.name("x")]), big.name("x")])), 0);
    big.add(big.define("Inv", [], big.call(inv, [big.name("x"), big.int(v < 0n ? -5 : 5)])), 0);
    big.model(big.INIT, "Init"), big.model(big.NEXT, "Next"), big.model(big.INVARIANT, "Inv");
    assert.equal((await big.check(["-strict"])).status, 0);
    const b = await big.check();
    assert.equal(b.status, 255);
    assert.match(b.error, /TLC can't handle a number this big\./);
  }
  console.log("PASS an IR's int past 64 bits");
  const rec = new IR();   // r = [a |-> "s"]; r' = [r EXCEPT !.a = "t\u00e9"]; Inv: r.a = "s"
  rec.module("R");
  rec.add(rec.variable("r"), 0);
  rec.add(rec.define("Init", [], rec.op(rec.EQ, [rec.name("r"), rec.record(["a"], [rec.string("s")])])), 0);
  const next = rec.except(rec.name("r"), [rec.path(["a"])], [rec.string("t\u00e9")]);
  rec.add(rec.define("Next", [], rec.op(rec.EQ, [rec.op(rec.PRIME, [rec.name("r")]), next])), 0);
  rec.add(rec.define("Inv", [], rec.op(rec.EQ, [rec.field(rec.name("r"), "a"), rec.string("s")])), 0);
  rec.model(rec.INIT, "Init"), rec.model(rec.NEXT, "Next"), rec.model(rec.INVARIANT, "Inv");
  assert.deepEqual((await rec.check()).result.states, [{ r: { a: "s" } }, { r: { a: "t\u00e9" } }]);
  console.log("PASS an IR's records, strings and EXCEPT");
  const more = new IR();   // tests/ir.c's more: a nested module, a label, a selector, \h2A, an AXIOM, a row
  more.module("V"), more.extends("Naturals");
  more.nested("Inner"), more.extends("Naturals"), more.add(more.constant("K", 0), 0);
  more.add(more.define("Twice", [], more.label("lab", [], more.call("*", [more.int(2), more.name("K")]))), 0);
  more.end();
  more.add(more.instance("I", [], "Inner", ["K"], [more.int(21)]), 0);
  more.add(more.constant("D", 1), 0);
  more.add(more.axiom(null, more.bool(0)), 0);
  more.add(more.theorem(null, more.assume_prove([more.bool(1)], more.bool(1))), 0);
  const lab = more.through(more.through(more.name("I"), "Twice", []), "lab", []);
  const row = more.op(more.EQ, [more.call("D", [more.int(0)]), more.int(5)]);
  more.add(more.assume(null, more.op(more.AND, [more.op(more.EQ, [lab, more.numeral("\\h2A")]), row])), 0);
  more.assign_in(null, "D", [more.int(0)], more.int(5));
  const v = await more.check();
  assert.deepEqual([v.status, v.error], [0, null]);
  console.log("PASS an IR's nested module, label, selector, numeral, AXIOM and row");
}

{   // cli.js reads a workspace's tlasm_modules, whose files are links to a member's
  const dir = mkdtempSync(join(tmpdir(), "manyan-links-"));
  try {
    mkdirSync(join(dir, "lib"));
    mkdirSync(join(dir, "tlasm_modules"));
    writeFileSync(join(dir, "lib", "Lib.tla"), "---- MODULE Lib ----\nOne == 1\n====\n");
    symlinkSync("../lib/Lib.tla", join(dir, "tlasm_modules", "Lib.tla"), "file");
    symlinkSync("gone", join(dir, "broken"), "file");
    symlinkSync(".", join(dir, "loop"), "dir");
    writeFileSync(join(dir, "Main.tla"), "---- MODULE Main ----\nEXTENDS Lib\nASSUME One = 1\n====\n");
    writeFileSync(join(dir, "Main.cfg"), "");
    writeFileSync(join(dir, "tlasm.json"), '{"tlasm": 1}');
    const cli = fileURLToPath(new URL("cli.js", import.meta.url));
    const r = spawnSync(process.execPath, [cli, "Main"], { cwd: dir, encoding: "utf8" });
    assert.equal(r.status, 0, r.stdout + r.stderr);
    console.log("PASS cli.js reads linked modules");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
