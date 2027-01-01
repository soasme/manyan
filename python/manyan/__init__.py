"""Manyan, a fast model checker for TLA+. The wheel installs the executable
itself onto the PATH; find_manyan_bin gives where, and run runs it, giving
what the check found as values. check does the same in this process, with
the library beside this file, through manyan.h."""
import contextlib
import ctypes
import json
import os
import subprocess
import sys
import sysconfig
import tempfile
import threading
from dataclasses import dataclass
from typing import Any, Optional


def find_manyan_bin():
    """The path of the manyan executable this package installed."""
    name = "manyan.exe" if sys.platform == "win32" else "manyan"
    schemes = [sysconfig.get_default_scheme()] if hasattr(sysconfig, "get_default_scheme") else []
    schemes.append(os.name + "_user")
    for scheme in schemes:
        path = os.path.join(sysconfig.get_path("scripts", scheme), name)
        if os.path.isfile(path):
            return path
    raise FileNotFoundError(name)


class Function(dict):
    """A TLA+ function, a record among them: a dict, hashable as a TLA+
    value is, so that a set holds it. Do not change one."""

    def __hash__(self):
        return hash(frozenset(self.items()))


class Printed(str):
    """A TLA+ value Python has no form for, such as a model value: TLC's text of it."""


@dataclass
class Result:
    """What the check found, as manyan.h's ManyanResult gives it."""
    states: list    # the first counterexample printed whole: each a Function of the variables that have a value
    actions: list   # the step into each state, as TLCGet("action") gives it; with a loop, one more steps back
    loop: int       # the state, from 1, the last steps back to: its own where it stutters; 0 for none
    violated: list  # the invariants and properties the report names violated
    generated: Optional[int]  # the counts reported last; None where none is
    distinct: Optional[int]
    left: Optional[int]
    depth: Optional[int]


@dataclass
class Run:
    status: int                # the exit status, TLC's: 0, or 12 for a violated invariant, ...
    output: str                # what manyan printed, standard output and error in order
    result: Optional[Result]   # None where no check began, as for a usage error
    error: Optional[str] = None   # its first error message, as printed; None for none (check, IR.check)
    at: Optional[tuple] = None    # where: (module, line, col, end_line, end_col), as the message names it


def value(x: Any) -> Any:
    """A TLA+ value from its JSON (-result): a boolean, integer or string as
    itself, a tuple a tuple, a set a frozenset, a function a Function; any
    other a Printed."""
    if isinstance(x, list):
        return tuple(value(e) for e in x)
    if not isinstance(x, dict):
        return x
    if "#set" in x:
        return frozenset(value(e) for e in x["#set"])
    if "#map" in x:
        return Function((value(k), value(v)) for k, v in x["#map"])
    if "#tla" in x:
        return Printed(x["#tla"])
    return Function((k, value(v)) for k, v in x.items())


def run(args, cwd=None, stdin=None):
    """Run manyan with the command line args in the directory cwd: its exit
    status, its output and what the check found."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "result.json")
        done = subprocess.run([find_manyan_bin(), "-result", path, *args], cwd=cwd, input=stdin,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        text = ""   # no file where the command was refused before a check
        if os.path.exists(path):
            with open(path, encoding="utf-8") as f:
                text = f.read()
    r = json.loads(text) if text else None
    if r is not None:
        r = Result(**{**r, "states": list(value(r["states"])), "actions": list(value(r["actions"]))})
    return Run(done.returncode, done.stdout, r)


def find_manyan_lib():
    """The path of the library this package installed: manyan.c built to link."""
    name = {"darwin": "libmanyan.dylib", "win32": "manyan.dll"}.get(sys.platform, "libmanyan.so")
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), name)
    if os.path.isfile(path):
        return path
    raise FileNotFoundError(name)


class _Result(ctypes.Structure):   # manyan.h's ManyanResult
    _fields_ = [("length", ctypes.c_size_t), ("states", ctypes.POINTER(ctypes.c_void_p)),
                ("actions", ctypes.POINTER(ctypes.c_void_p)), ("loop", ctypes.c_size_t),
                ("violated", ctypes.POINTER(ctypes.c_char_p)), ("generated", ctypes.c_int64),
                ("distinct", ctypes.c_int64), ("left", ctypes.c_int64), ("depth", ctypes.c_int64)]


_Strings = ctypes.POINTER(ctypes.c_char_p)


class _Location(ctypes.Structure):   # manyan.h's ManyanLocation
    _fields_ = [("module", ctypes.c_char_p), ("line", ctypes.c_int), ("col", ctypes.c_int),
                ("end_line", ctypes.c_int), ("end_col", ctypes.c_int)]


class _Options(ctypes.Structure):   # manyan.h's ManyanOptions, in its order
    _fields_ = [("spec", ctypes.c_char_p), ("config", ctypes.c_char_p), ("check_deadlock", ctypes.c_int), ("lncheck_end", ctypes.c_int),
                ("dump", ctypes.c_char_p), ("dump_actions", ctypes.c_int), ("dump_text", ctypes.c_int), ("nowarning", ctypes.c_int),
                ("difftrace", ctypes.c_int), ("view", ctypes.c_int), ("keep_going", ctypes.c_int),
                ("stack", ctypes.c_int), ("user_file", ctypes.c_char_p), ("workers", ctypes.c_int),
                ("simulate", ctypes.c_int), ("generate", ctypes.c_int), ("action_stats", ctypes.c_int), ("traces", ctypes.c_long),
                ("depth", ctypes.c_long), ("depth_given", ctypes.c_int), ("seed", ctypes.c_longlong), ("seed_given", ctypes.c_int),
                ("fp", ctypes.c_int), ("aril", ctypes.c_longlong), ("trace_file", ctypes.c_char_p),
                ("properties", _Strings), ("symbolic", ctypes.c_int), ("length", ctypes.c_long), ("length_given", ctypes.c_int),
                ("cinit", ctypes.c_char_p), ("max_error", ctypes.c_long), ("run_dir", ctypes.c_char_p),
                ("typecheck", ctypes.c_int), ("lint", ctypes.c_int), ("fmt", ctypes.c_int), ("invariants", _Strings), ("postconditions", _Strings),
                ("dump_trace", ctypes.c_char_p), ("dump_traces", _Strings), ("no_te_spec", ctypes.c_int), ("te_spec", ctypes.c_int), ("no_te_json", ctypes.c_int), ("te_spec_out", ctypes.c_char_p), ("load_trace", ctypes.c_char_p), ("metadir", ctypes.c_char_p), ("fpmem", ctypes.c_double), ("checkpoint", ctypes.c_double), ("recover", ctypes.c_char_p), ("gzip", ctypes.c_int), ("messages_as_errors", ctypes.c_char_p), ("suppress_messages", ctypes.c_char_p), ("allow_io", ctypes.c_int), ("max_set_size", ctypes.c_longlong), ("max_set_size_given", ctypes.c_int), ("dfid", ctypes.c_long), ("dfid_given", ctypes.c_int), ("terse", ctypes.c_int), ("coverage", ctypes.c_int), ("coverage_given", ctypes.c_int), ("tool", ctypes.c_int), ("integers", ctypes.c_int), ("validate_trace", ctypes.c_char_p), ("strict", ctypes.c_int), ("minimize", ctypes.c_int), ("timeout", ctypes.c_double), ("memory", ctypes.c_longlong), ("result", ctypes.POINTER(_Result))]


_lib = None
_lock = threading.Lock()   # a process checks one model at a time
_BOOL, _INT, _STRING, _MODEL, _TUPLE, _FUNCTION, _SET = range(7)   # ManyanKind


def _load():
    global _lib
    if _lib is None:
        lib = ctypes.CDLL(find_manyan_lib())
        vp, size = ctypes.c_void_p, ctypes.c_size_t
        for name, res, args in [("manyan_check", ctypes.c_int, [ctypes.POINTER(_Options)]),
                                ("manyan_std_init", ctypes.c_int, []), ("manyan_cancel", None, []), ("manyan_kind", ctypes.c_int, [vp]),
                                ("manyan_is_true", ctypes.c_int, [vp]), ("manyan_int_value", ctypes.c_int64, [vp]),
                                ("manyan_string_value", ctypes.c_void_p, [vp, ctypes.POINTER(size)]),
                                ("manyan_size", size, [vp]), ("manyan_key", vp, [vp, size]),
                                ("manyan_value", vp, [vp, size]), ("manyan_elements", vp, [vp]),
                                ("manyan_element", vp, [vp, size]), ("manyan_print", ctypes.c_char_p, [vp]),
                                ("manyan_explore", ctypes.c_int, [ctypes.POINTER(_Options)]),
                                ("manyan_initial", ctypes.c_char_p, []), ("manyan_next", ctypes.c_char_p, [ctypes.c_long]),
                                ("manyan_eval", ctypes.c_char_p, [ctypes.c_long, ctypes.c_char_p]),
                                ("manyan_error", ctypes.c_char_p, []), ("manyan_error_at", _Location, []),
                                ("manyan_ir_new", vp, [ctypes.c_int]), ("manyan_ir_free", None, [vp]),
                                ("manyan_ir_error", ctypes.c_char_p, [vp]),
                                ("manyan_check_ir", ctypes.c_int, [vp, ctypes.POINTER(_Options)])]:
            f = getattr(lib, name)
            f.restype, f.argtypes = res, args
        for name, codes in IR._calls.items():
            f = getattr(lib, "manyan_ir_" + name)
            f.restype, f.argtypes = ctypes.c_uint32, [vp] + [_IR_TYPES[c] for c in codes]
        if lib.manyan_std_init():
            raise MemoryError("manyan_std_init")
        _lib = lib
    return _lib


def _value(lib, v):
    """A TLA+ value from manyan.h's, as value gives it from JSON."""
    kind = lib.manyan_kind(v)
    if kind == _BOOL:
        return bool(lib.manyan_is_true(v))
    if kind == _INT:
        return lib.manyan_int_value(v)
    if kind == _STRING:
        n = ctypes.c_size_t()
        return ctypes.string_at(lib.manyan_string_value(v, ctypes.byref(n)), n.value).decode()
    if kind == _TUPLE:
        return tuple(_value(lib, lib.manyan_value(v, i)) for i in range(lib.manyan_size(v)))
    if kind == _FUNCTION:
        return Function((_value(lib, lib.manyan_key(v, i)), _value(lib, lib.manyan_value(v, i)))
                        for i in range(lib.manyan_size(v)))
    e = lib.manyan_elements(v) if kind == _SET else None
    if e:
        return frozenset(_value(lib, lib.manyan_element(e, i)) for i in range(lib.manyan_size(e)))
    return Printed(lib.manyan_print(v).decode())


def _bytes(x):
    """x for C, which would end it at a NUL byte."""
    b = os.fsencode(x)
    if b"\0" in b:
        raise ValueError(f"embedded null byte: {x!r}")
    return b


def _strings(xs, keep):
    a = (ctypes.c_char_p * (len(xs) + 1))(*[_bytes(x) for x in xs], None)
    keep.append(a)
    return a


_generation = 0   # the checks begun: a Model is of the one it began


def _options(caller, spec, options, keep):
    """manyan.h's ManyanOptions of spec and options, by name, as caller takes them."""
    o = _Options(spec=_bytes(spec), check_deadlock=1)
    fields = dict(_Options._fields_)
    for name, x in options.items():
        if name not in fields or name in ("spec", "result") or name.endswith("_given"):
            raise TypeError(f"{caller}() got an unexpected keyword argument {name!r}")
        if x is None:
            continue
        if name + "_given" in fields:
            setattr(o, name + "_given", 1)
        if isinstance(x, (list, tuple)):
            x = _strings(x, keep)
        elif isinstance(x, (str, os.PathLike)):
            x = _bytes(x)
        setattr(o, name, x)
    return o


def _held(call):
    """call(), and what it printed, which the library flushes, to standard
    output and error: held, as the library prints to the process's own."""
    sys.stdout.flush(), sys.stderr.flush()
    with tempfile.TemporaryFile() as out:
        saved = os.dup(1), os.dup(2)
        os.dup2(out.fileno(), 1), os.dup2(out.fileno(), 2)
        try:
            r = call()
        finally:
            os.dup2(saved[0], 1), os.dup2(saved[1], 2)
            os.close(saved[0]), os.close(saved[1])
        out.seek(0)
        return r, out.read().decode(errors="replace")


def _interruptible(lib, call):
    """call(lib). Python runs a signal's handler between its own steps, so on
    the main thread the call is made on another, and this one waits: what a
    handler raises, as Ctrl-C's KeyboardInterrupt, cancels the check."""
    if threading.current_thread() is not threading.main_thread():
        return call(lib)
    done, ended = [], threading.Event()

    def work():
        try:
            done.append((call(lib), None))
        except BaseException as e:
            done.append((None, e))
        finally:
            ended.set()
    import resource   # not on Windows, which has no library to check with
    deep = resource.getrlimit(resource.RLIMIT_STACK)[0]   # the main thread's stack: as deep a recursion
    was = threading.stack_size(64 << 20 if deep == resource.RLIM_INFINITY else deep)
    try:
        threading.Thread(target=work, daemon=True).start()
    finally:
        threading.stack_size(was)
    try:
        # a signal the kernel gives another thread does not wake this one, so
        # it wakes itself to run the handler (#1695)
        while not ended.wait(0.1):
            pass
    except BaseException:
        while not ended.is_set():   # the check prints and holds memory until it ends
            try:
                lib.manyan_cancel()
                ended.wait(0.1)
            except BaseException:
                pass
        raise
    status, failed = done[0]
    if failed is not None:
        raise failed
    return status


def check(spec, **options):
    """Check the model spec (a path, with or without .tla) in this process:
    its exit status, what it printed and what it found. options are those
    of manyan.h's ManyanOptions, by name: config="M.cfg", workers=4,
    check_deadlock=False, invariants=["x < 3"], seed=1, timeout=60 (seconds),
    memory=2**30 (bytes), ... Its output is
    standard output's and error's, which it holds for the check."""
    keep = []
    o = _options("check", spec, options, keep)
    return _check(lambda lib: lib.manyan_check(ctypes.byref(o)), o)


def _check(call, o):
    global _generation
    r = _Result()
    o.result = ctypes.pointer(r)
    with _lock:
        lib = _load()
        _generation += 1
        status, output = _held(lambda: _interruptible(lib, call))
        violated = []
        if r.violated:
            while r.violated[len(violated)]:
                violated.append(r.violated[len(violated)].decode())
        count = [None if c < 0 else c for c in (r.generated, r.distinct, r.left, r.depth)]
        result = Result([_value(lib, r.states[i]) for i in range(r.length)],
                        [_value(lib, r.actions[i]) for i in range(r.length + (r.loop > 0))],
                        r.loop, violated, *count)
        error, at = lib.manyan_error(), lib.manyan_error_at()
        where = (at.module.decode(), at.line, at.col, at.end_line, at.end_col) if at.module else None
    return Run(status, output, result, error and error.decode(), where)


_Node = ctypes.c_uint32
_IR_TYPES = {"s": ctypes.c_char_p, "i": ctypes.c_int, "I": ctypes.c_int64, "e": _Node, "z": ctypes.c_size_t,
             "N": ctypes.POINTER(_Node), "S": ctypes.POINTER(ctypes.c_char_p)}


class IR:
    """A model built in memory, as a frontend builds it with manyan.h's IR,
    in place of a module's text and its configuration: each call of
    manyan_ir_NAME a method NAME (if_, lambda_ and except_ for Python's
    keywords), which gives the node made, an int; a count and its arrays
    one list each (ir.define("Inv", [], ir.call("<", [x, ir.int(3)]))),
    and path's steps one list, each a node or a str for a field. A misuse
    makes no node, and error says the first. See docs/frontend.md."""

    # the calls' arguments past the builder: s a str (or None), i an int,
    # I an int64, e a node (or None), z a size, or the count of the list
    # after it, N a list of nodes, S of strs
    _calls = {"module": "s", "extends": "s", "add": "ei", "constant": "si", "variable": "s", "param": "si",
              "define": "szNe", "function_def": "szNe", "recursive": "si", "instance": "szNszSN", "assume": "se",
              "theorem": "se", "bool": "i", "int": "I", "numeral": "s", "string": "sz", "name": "s", "call": "szN",
              "through": "eszN", "op": "izN", "lambda": "zNe", "bounds": "zSie", "bind": "izNe", "let": "zNe",
              "if": "eee", "case": "zNNe", "record": "zSN", "record_set": "zSN", "field": "es", "path": "zNS",
              "except": "ezNN", "at": "", "fairness": "iee", "model_value": "s", "model": "is", "assign": "se",
              "replace": "ss", "locate": "iiii", "locate_part": "eziiii", "label": "szSe", "assume_prove": "zNe",
              "axiom": "se", "nested": "s", "end": "", "assign_in": "sszNe", "replace_in": "sss"}
    AND, OR, NOT, IMPLIES, EQUIV, EQ, NEQ, IN, NOTIN, CUP, CAP, SETMINUS, SUBSETEQ, SUBSET, UNION, DOMAIN, \
        PRIME, UNCHANGED, ENABLED, ALWAYS, EVENTUALLY, LEADSTO, TIMES, CDOT, WHILE, BOOLEAN, STRING, AND_LIST, \
        OR_LIST, SET_ENUM, TUPLE, APPLY, FUNCTION_SET, SQ_ACTION, ANGLE_ACTION = range(35)   # ManyanOp
    FORALL, EXISTS, CHOOSE, FILTER, MAP, FUNCTION, TFORALL, TEXISTS = range(8)   # ManyanBinder
    INIT, NEXT, SPECIFICATION, INVARIANT, PROPERTY, CONSTRAINT, ACTION_CONSTRAINT, SYMMETRY, VIEW, ALIAS, \
        POSTCONDITION, CHECK_DEADLOCK, POSSIBLE, PERIODIC, RL_REWARD = range(15)   # ManyanModel

    def __init__(self, version=1):
        self._lib = _load()
        self._ir = self._lib.manyan_ir_new(version)
        if not self._ir:
            raise ValueError(f"IR version {version}: not this library's")
        self._span = (0, 0, 0, 0)   # locate's last

    @contextlib.contextmanager
    def located(self, line, col, end_line, end_col):
        """Locate the nodes made in a with block, then where it was before:
        a parent made after its children keeps its own place."""
        before = self._span
        self.locate(line, col, end_line, end_col)
        try:
            yield
        finally:
            self.locate(*before)

    def __del__(self):
        if getattr(self, "_ir", None):
            self._lib.manyan_ir_free(self._ir)

    @property
    def error(self):
        """The builder's first misuse, or None."""
        e = self._lib.manyan_ir_error(self._ir)
        return e and e.decode()

    def __getattr__(self, name):
        name = name.rstrip("_")   # if_, lambda_, except_: Python's keywords
        codes = IR._calls.get(name)
        if codes is None:
            raise AttributeError(name)
        f = getattr(self._lib, "manyan_ir_" + name)

        def call(*args):
            if name == "locate":
                self._span = args
            if name == "int" and not -2**63 <= args[0] < 2**63:   # past int64: its numeral, of any size
                n = self.numeral(str(abs(args[0])))
                return n if args[0] > 0 else self.call("-.", [n])
            if name == "string":   # its bytes and their count
                b = args[0].encode()
                return f(self._ir, b, len(b))
            if name == "path":   # each step a node, or a str for a field
                args = ([0 if isinstance(k, str) else k for k in args[0]], [k if isinstance(k, str) else None for k in args[0]])
            args, c = list(args), []
            for code in codes:
                if code == "z" and isinstance(args[0], list):   # a list's count
                    c.append(len(args[0]))
                    continue
                x = args.pop(0)
                if code in "NS":
                    x = ((_Node if code == "N" else ctypes.c_char_p) * max(len(x), 1))(
                        *[k.encode() if isinstance(k, str) else k for k in x])
                elif code == "s" and x is not None:
                    x = x.encode()
                c.append(x or 0 if code == "e" else x)
            return f(self._ir, *c)
        return call

    def check(self, **options):
        """Check the model built, as check does a module's: options those
        of check, but spec and config, which the IR gives."""
        keep = []
        o = _options("check", "", options, keep)
        return _check(lambda lib: lib.manyan_check_ir(self._ir, ctypes.byref(o)), o)
