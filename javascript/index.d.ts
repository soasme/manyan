/** A TLA+ value: a boolean, number or string as itself, a tuple as an Array, a
 * record (a function from names) as an Object, another function as a Map, a
 * set as a Set; any other, as a model value, as `{ "#tla": text }`, TLC's text
 * of it, which no record is: no name holds a #. */
export type Value =
  | boolean | number | string | Value[] | { [field: string]: Value } | Map<Value, Value> | Set<Value>
  | { "#tla": string };

/** What the check found, as manyan.h's ManyanResult gives it. */
export interface ManyanResult {
  /** The first counterexample printed whole: each state a record of the variables that have a value. */
  states: Record<string, Value>[];
  /** The step into each state, as TLCGet("action") gives it; with a loop, one more steps back. */
  actions: { name: string; location: Record<string, Value>; [field: string]: Value }[];
  /** The state, from 1, the last steps back to: its own where it stutters; 0 for none. */
  loop: number;
  /** The invariants and properties the report names violated. */
  violated: string[];
  /** The counts reported last; null where none is. */
  generated: number | null;
  distinct: number | null;
  left: number | null;
  depth: number | null;
}

export interface Result {
  /** The exit status, TLC's: 0, or 12 for a violated invariant, ... */
  status: number;
  /** What manyan printed, standard output and error in order. */
  output: string;
  /** The directory's files after the run, those manyan wrote among them. */
  files: Record<string, Uint8Array>;
  /** What the check found, as values; null where no check began, as for a usage error. */
  result: ManyanResult | null;
}

/** Run manyan with the command line `args` in a directory holding `files`. */
export function run(
  args: string[],
  options?: { files?: Record<string, string | Uint8Array>; stdin?: string; signal?: AbortSignal },
): Promise<Result>;

/** A state of a behavior, with the step into it. */
export interface Step {
  /** Its id in the Model that found it; -1 for none, as one read from ITF. */
  id: number;
  /** Each variable's value. */
  state: Record<string, Value>;
  /** The action into it; null for an initial state. */
  action: string | null;
  /** The action's parameters' values, as `\E v \in S : Send(v)` gives `{ v }`. */
  parameters: Record<string, Value>;
  /** The invariants it violates. */
  violated: string[];
}

/**
 * A system under test, as replay and walk drive it: its method named as each
 * step's action does that action, given its parameters, or else its step();
 * its state(), if it has one, shows some of the variables, as the spec has them.
 */
export interface Driver {
  init?(): unknown;
  state?(): Record<string, Value> | Promise<Record<string, Value>>;
  step?(action: string, parameters: Record<string, Value>): unknown;
  [action: string]: unknown;
}

/** The system did not do what the spec allows. */
export class Mismatch extends Error {}

/** A spec loaded in a Worker of its own to step, for model-based testing. */
export class Model {
  /** The model of the command line `args` in a directory holding `files`, as run's. */
  static load(args: string[], options?: { files?: Record<string, string | Uint8Array> }): Promise<Model>;
  /** What loading and stepping the model printed. */
  output: string;
  /** Ends the model and its Worker. */
  close(): void;
  /** The initial states, each found anew. */
  initial(): Promise<Step[]>;
  /** The successors of a state this model found, each found anew. */
  next(step: Step): Promise<Step[]>;
  /** The value of an expression of the root module in a state. */
  eval(step: Step, expr: string): Promise<Value>;
  /** Up to n shortest behaviors to states where test, an expression or a function of a step, holds. */
  sample(test: string | ((step: Step) => boolean | Promise<boolean>), options?: { n?: number; depth?: number }): Promise<Step[][]>;
  /** n random behaviors of up to depth states. */
  simulate(options?: { n?: number; depth?: number; seed?: number }): Promise<Step[][]>;
  /** Steps the spec and the driver together, up to depth states; rejects with a Mismatch where they part. */
  walk(driver: Driver, options?: { depth?: number; seed?: number }): Promise<Step[]>;
}

/** Runs behavior on the driver; rejects with a Mismatch where its state() differs from the spec's. */
export function replay(behavior: Step[], driver: Driver): Promise<void>;

/** behavior in the Informal Trace Format, with Quint's mbt::actionTaken and mbt::nondetPicks. */
export function toItf(behavior: Step[]): object;

/** The behavior an ITF trace holds. */
export function fromItf(trace: object): Step[];
