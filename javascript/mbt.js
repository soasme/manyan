// Model-based testing: tests of a system generated from its TLA+ spec, as
// Python's manyan.mbt generates them. A Model is the spec loaded in a Worker
// of its own, stepped from JavaScript. Offline, sample gives the shortest
// behaviors to states a test predicate holds in, as Modelator's sample does,
// and simulate random ones, as Quint's run does; toItf writes one as ITF with
// Quint's mbt::actionTaken and mbt::nondetPicks, and replay runs one on the
// system through a driver. Online, walk steps the spec and the system
// together, the system choosing among the successors the spec allows.

import { compile, spawn } from "./thread.js";
import { decode, equal } from "./value.js";

/** The system did not do what the spec allows. */
export class Mismatch extends Error {
  name = "Mismatch";
}

export class Model {
  #worker;
  #keys = new Map();   // each state's JSON, by id: what tells states apart

  /** What loading and stepping the model printed. */
  output = "";

  constructor(worker, output) {
    this.#worker = worker;
    this.output = output;
  }

  /** The model of the command line args in a directory holding files, as run's. */
  static async load(args, { files = {} } = {}) {
    const module = await compile();
    const worker = spawn();
    const { status, output } = await worker.ask({ module, args, files, explore: true });
    if (status) {
      worker.terminate();
      throw new Error(`manyan: the model does not load (exit ${status}):\n${output}`);
    }
    return new Model(worker, output);
  }

  /** Ends the model and its Worker. */
  close() {
    this.#worker.terminate();
  }

  async #ask(op, id, expr) {
    const { answer, output } = await this.#worker.ask({ op, id, expr });
    this.output += output;
    const r = JSON.parse(answer);
    if (r && typeof r === "object" && !Array.isArray(r) && "error" in r && Object.keys(r).length === 1) throw new Error(r.error);
    return r;
  }

  #steps(r) {
    return r.map((s) => {
      this.#keys.set(s.id, JSON.stringify(s.state));
      return { id: s.id, state: decode(s.state), action: s.action ?? null, parameters: decode(s.parameters ?? {}), violated: s.violated ?? [] };
    });
  }

  /** The initial states, each found anew. */
  async initial() {
    return this.#steps(await this.#ask("initial", -1));
  }

  /** The successors of step, a state this model found, each found anew. */
  async next(step) {
    return this.#steps(await this.#ask("next", step.id));
  }

  /** The value of expr, an expression of the root module, in step. */
  async eval(step, expr) {
    return decode(await this.#ask("eval", step.id, expr));
  }

  /**
   * Up to n behaviors, each an Array of steps, to n states where test holds,
   * the nearest first: shortest, as a search finds them. test is an
   * expression of the root module or a function of a step. depth bounds
   * their states.
   */
  async sample(test, { n = 1, depth = Infinity } = {}) {
    const holds = typeof test === "function" ? test : async (step) => (await this.eval(step, test)) === true;
    const found = [], seen = new Set();
    const queue = (await this.initial()).map((s) => [s]);
    while (queue.length && found.length < n) {
      const behavior = queue.shift(), last = behavior.at(-1), key = this.#keys.get(last.id);
      if (seen.has(key)) continue;
      seen.add(key);
      if (await holds(last)) found.push(behavior);
      else if (behavior.length < depth) {
        for (const s of await this.next(last)) if (!seen.has(this.#keys.get(s.id))) queue.push([...behavior, s]);
      }
    }
    return found;
  }

  /** n random behaviors of up to depth states, each step drawn among the successors. */
  async simulate({ n = 1, depth = 10, seed } = {}) {
    const pick = random(seed), behaviors = [];
    for (let i = 0; i < n; i++) {
      const initial = await this.initial();
      const behavior = initial.length ? [pick(initial)] : [];
      while (behavior.length && behavior.length < depth) {
        const steps = await this.next(behavior.at(-1));
        if (!steps.length) break;
        behavior.push(pick(steps));
      }
      behaviors.push(behavior);
    }
    return behaviors;
  }

  /**
   * Online testing: from an initial state the driver's state() shows, up to
   * depth states, each step an action the spec allows, drawn at random, done
   * by the driver, then among the states it may reach one the driver's
   * state() shows. Resolves to the behavior; rejects with a Mismatch where
   * no state the spec allows is the system's.
   */
  async walk(driver, { depth = 10, seed } = {}) {
    const pick = random(seed);
    const initial = await this.initial();
    await driver.init?.();
    const behavior = [await observed(driver, initial, "initial state")];
    while (behavior.length < depth) {
      const steps = await this.next(behavior.at(-1));
      if (!steps.length) break;
      const choice = pick(steps);
      await act(driver, choice);
      const same = steps.filter((s) => s.action === choice.action && equal(s.parameters, choice.parameters));
      behavior.push(await observed(driver, same, `step ${behavior.length}, ${choice.action}`));
    }
    return behavior;
  }
}

// Draws from an Array: seeded, as mulberry32, where seed is given.
function random(seed) {
  if (seed === undefined) return (a) => a[Math.floor(Math.random() * a.length)];
  let t = seed >>> 0;
  return (a) => {
    t = (t + 0x6d2b79f5) >>> 0;
    let r = Math.imul(t ^ (t >>> 15), t | 1);
    r ^= r + Math.imul(r ^ (r >>> 7), r | 61);
    return a[Math.floor((((r ^ (r >>> 14)) >>> 0) / 4294967296) * a.length)];
  };
}

const matches = (step, seen) => Object.entries(seen).every(([k, v]) => k in step.state && equal(step.state[k], v));

async function observed(driver, steps, where) {
  if (!driver.state) return steps[0];
  const seen = await driver.state();
  const fit = steps.find((s) => matches(s, seen));
  if (!fit) throw new Mismatch(`${where}: the system's state ${show(seen)} is none the spec allows: ${show(steps.map((s) => s.state))}`);
  return fit;
}

// The driver does step's action: its method of that name, given the
// action's parameters, or else its step(action, parameters).
async function act(driver, step) {
  if (typeof driver[step.action] === "function") await driver[step.action](step.parameters);
  else await driver.step(step.action, step.parameters);
}

const show = (x) => JSON.stringify(x, (_, v) => (v instanceof Set ? [...v] : v instanceof Map ? Object.fromEntries(v) : v));

/**
 * Offline testing: the driver does each step of behavior after the first;
 * after its init() and each step, its state(), if it has one, must show
 * what the step's state has, or this rejects with a Mismatch.
 */
export async function replay(behavior, driver) {
  await driver.init?.();
  for (const [i, step] of behavior.entries()) {
    if (i) await act(driver, step);
    if (!driver.state) continue;
    const seen = await driver.state();
    if (!matches(step, seen)) {
      throw new Mismatch(`state ${i + 1}${step.action ? ", after " + step.action : ""}: the system's ${show(seen)}, the spec's ${show(step.state)}`);
    }
  }
}

function itf(x) {
  if (typeof x === "number") return { "#bigint": String(x) };
  if (Array.isArray(x)) return x.map(itf);
  if (x instanceof Set) return { "#set": [...x].map(itf) };
  if (x instanceof Map) return { "#map": [...x].map(([k, v]) => [itf(k), itf(v)]) };
  if (x && typeof x === "object" && "#tla" in x) return { "#unserializable": x["#tla"] };
  if (x && typeof x === "object") return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, itf(v)]));
  return x;
}

/**
 * behavior in the Informal Trace Format, as Apalache and Quint write it, with
 * Quint's mbt::actionTaken ("init" for the first) and mbt::nondetPicks, the
 * action's parameters: an object for JSON.stringify.
 */
export function toItf(behavior) {
  const vars = [...new Set(behavior.flatMap((s) => Object.keys(s.state)))].sort();
  return {
    "#meta": { format: "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html", description: "Created by Manyan" },
    vars,
    states: behavior.map((s, i) => ({
      "#meta": { index: i }, "mbt::actionTaken": s.action ?? "init", "mbt::nondetPicks": itf(s.parameters), ...itf(s.state),
    })),
  };
}

function from(x) {
  if (Array.isArray(x)) return x.map(from);
  if (!x || typeof x !== "object") return x;
  if ("#bigint" in x) return Number(x["#bigint"]);
  if ("#tup" in x) return x["#tup"].map(from);
  if ("#set" in x) return new Set(x["#set"].map(from));
  if ("#map" in x) return new Map(x["#map"].map(([k, v]) => [from(k), from(v)]));
  if ("#unserializable" in x) return { "#tla": x["#unserializable"] };
  return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, from(v)]));
}

/** The behavior an ITF trace (an object, as JSON.parse gives it) holds, its actions Quint's mbt::actionTaken. */
export function fromItf(trace) {
  return trace.states.map((s, i) => {
    const action = s["mbt::actionTaken"];
    const state = Object.fromEntries(Object.entries(s).filter(([k]) => !k.startsWith("#") && !k.startsWith("mbt::")).map(([k, v]) => [k, from(v)]));
    return { id: -1, state, action: i === 0 || action === "init" || action === undefined ? null : action,
             parameters: from(s["mbt::nondetPicks"] ?? {}), violated: [] };
  });
}
