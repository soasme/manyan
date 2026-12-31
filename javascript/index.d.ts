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
  /** The exit status, TLC's: 0, or 12 for a violated invariant, ...; 124 or 125 past -timeout or -memory. */
  status: number;
  /** What manyan printed, standard output and error in order. */
  output: string;
  /** The directory's files after the run, those manyan wrote among them. */
  files: Record<string, Uint8Array>;
  /** What the check found, as values; null where no check began, as for a usage error. */
  result: ManyanResult | null;
}

/** Run manyan with the command line `args` in a directory holding `files`:
 * `["-timeout", "60", "-memory", "500M", "M"]` stops within limits, with status 124 or 125.
 * It starts in `dir` of that directory, "" by default: the `tlasm.json` and
 * `tlasm_modules/` above it are found as the native build finds them. */
export function run(
  args: string[],
  options?: { files?: Record<string, string | Uint8Array>; stdin?: string; dir?: string; signal?: AbortSignal },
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
  /** The model of the command line `args` in a directory holding `files`, as run's.
   * `-timeout` and `-memory` limit the load and then each step; one stopped by them ends the model. */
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
  /** Up to n shortest behaviors to states where test, an expression or a function of a step, holds. The search goes no further than such a state, so one reached only through another is not found. */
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

/** A node an IR made: a number, 0 for none. */
export type Node = number;

/** What an IR's check gave: run's, with its first error and where, null for none. */
export interface IRResult {
  status: number;
  output: string;
  result: ManyanResult | null;
  error: string | null;
  at: { module: string; line: number; col: number; endLine: number; endCol: number } | null;
}

/**
 * A model built in memory, as a frontend builds it with manyan.h's IR, in
 * place of a module's text and its configuration (docs/frontend.md): each
 * call of manyan_ir_NAME a method NAME, a count and its arrays one array.
 * A misuse makes the check fail with its first error.
 */
export class IR {
  readonly AND: number; readonly OR: number; readonly NOT: number; readonly IMPLIES: number; readonly EQUIV: number;
  readonly EQ: number; readonly NEQ: number; readonly IN: number; readonly NOTIN: number; readonly CUP: number;
  readonly CAP: number; readonly SETMINUS: number; readonly SUBSETEQ: number; readonly SUBSET: number; readonly UNION: number;
  readonly DOMAIN: number; readonly PRIME: number; readonly UNCHANGED: number; readonly ENABLED: number; readonly ALWAYS: number;
  readonly EVENTUALLY: number; readonly LEADSTO: number; readonly TIMES: number; readonly CDOT: number; readonly WHILE: number;
  readonly BOOLEAN: number; readonly STRING: number; readonly AND_LIST: number; readonly OR_LIST: number; readonly SET_ENUM: number;
  readonly TUPLE: number; readonly APPLY: number; readonly FUNCTION_SET: number; readonly SQ_ACTION: number; readonly ANGLE_ACTION: number;
  readonly FORALL: number; readonly EXISTS: number; readonly CHOOSE: number; readonly FILTER: number; readonly MAP: number;
  readonly FUNCTION: number; readonly TFORALL: number; readonly TEXISTS: number;
  readonly INIT: number; readonly NEXT: number; readonly SPECIFICATION: number; readonly INVARIANT: number; readonly PROPERTY: number;
  readonly CONSTRAINT: number; readonly ACTION_CONSTRAINT: number; readonly SYMMETRY: number; readonly VIEW: number; readonly ALIAS: number;
  readonly POSTCONDITION: number; readonly CHECK_DEADLOCK: number; readonly POSSIBLE: number; readonly PERIODIC: number;
  readonly RL_REWARD: number;
  locate(line: number, col: number, endLine: number, endCol: number): void;
  locate_part(node: Node, part: number, line: number, col: number, endLine: number, endCol: number): void;
  module(name: string): Node;
  /** A module nested in the one begun last, after what it holds; end ends it. */
  nested(name: string): Node;
  end(): Node;
  extends(module: string): Node;
  add(unit: Node, local: 0 | 1): Node;
  constant(name: string, arity: number): Node;
  variable(name: string): Node;
  param(name: string, arity: number): Node;
  define(name: string, params: Node[], body: Node): Node;
  function_def(name: string, bounds: Node[], body: Node): Node;
  recursive(name: string, arity: number): Node;
  instance(name: string | null, params: Node[], module: string, targets: string[], exprs: Node[]): Node;
  assume(name: string | null, e: Node): Node;
  /** An assumption TLC does not evaluate. */
  axiom(name: string | null, e: Node): Node;
  theorem(name: string | null, e: Node): Node;
  /** ASSUME assumptions PROVE goal: a theorem's statement, or an assumption of one. */
  assume_prove(assumptions: Node[], goal: Node): Node;
  bool(b: boolean | 0 | 1): Node;
  int(n: number | bigint): Node;
  /** As TLA+ writes it: "42", "\\h2A", "4.2". */
  numeral(numeral: string): Node;
  string(s: string): Node;
  name(name: string): Node;
  call(name: string, args: Node[]): Node;
  /** prefix!name(args); name may be a subexpression selector, "1", "<<", ">>", ":", "@", or "()" for !(args). */
  through(prefix: Node, name: string, args: Node[]): Node;
  op(op: number, args: Node[]): Node;
  lambda(params: Node[], body: Node): Node;
  bounds(names: string[], tuple: 0 | 1, set: Node): Node;
  bind(binder: number, bounds: Node[], body: Node): Node;
  let(defs: Node[], body: Node): Node;
  if(cond: Node, then: Node, other: Node): Node;
  case(guards: Node[], arms: Node[], other: Node): Node;
  record(fields: string[], values: Node[]): Node;
  record_set(fields: string[], sets: Node[]): Node;
  field(record: Node, field: string): Node;
  /** A path of EXCEPT: each step a key, or a string for a field. */
  path(steps: (Node | string)[]): Node;
  except(f: Node, paths: Node[], values: Node[]): Node;
  at(): Node;
  /** name(params) :: body */
  label(name: string, params: string[], body: Node): Node;
  fairness(strong: 0 | 1, vars: Node, action: Node): Node;
  model_value(name: string): Node;
  model(statement: number, name: string): Node;
  assign(constant: string, value: Node): Node;
  replace(constant: string, definition: string): Node;
  /** CONSTANT c(args) = [module] value; module null for none. */
  assign_in(module: string | null, constant: string, args: Node[], value: Node): Node;
  /** CONSTANT c <- [module] definition */
  replace_in(module: string | null, constant: string, definition: string): Node;
  /** Check it with the command line `args` of run, but for SPEC and -config, which the IR gives. */
  check(args?: string[], options?: { signal?: AbortSignal }): Promise<IRResult>;
}
