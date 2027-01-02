"""Run the specification tests (tests/spec) on a model checker.

usage: spec_runner.py "ENGINE [ARGS]" [--oracle TLC] [--bless] [--only SUBSTRING] [--strict] [--no-exec] [--ir]

A test is NAME.tla: a module, then, after the line that ends it, the model
configuration (SANY ignores text after a module). NAME.out is the
normalized output (docs/standards/output.md, 3.2) and exit status.
Modules a test uses go in a sibling NAME.files directory. Each test is
staged in a temporary directory and run as `ENGINE OPTIONS -config
NAME.cfg NAME`, OPTIONS being those of a line `\\* options: ...` in it (which may give
its own -config; the configuration is also the engine's standard input, or
NAME.in where a test has one).
A state graph it dumps (`-dump dot FILE`) follows its output, its states
numbered in order of appearance, as fingerprints differ; then the states
it dumps (`-dump FILE`), the behaviors it writes (`-simulate file=FILE`)
the counterexample (`-dumpTrace json|tla FILE`) and the report of a trace (`-validateReport FILE`); with `-generateSpecTE`, the
trace spec too, and the line naming it, its time N, but for the module that
reads the behavior from TLC's own file. The time naming an `-inv` expression is N.

NAME.out is Manyan's: --bless writes it from the engine, and a change to
it is a change to the output specification. With --oracle, the oracle (a
command running TLC) must produce NAME.out too, but for a test with a line
`\\* semantics: WHY`, where TLC's verdict is wrong (docs/manual.md says
where) and it must differ. The oracle does not run a test with an option
in ORACLE_SKIPS, nor a test in NO_ORACLE.
A test with a line `\\* needs: fork` checks what only forked workers do, and
is left out for an engine that cannot fork (native Windows, WebAssembly).
A test with a line `\\* needs: shared memory` checks a bound on what workers
share, counted once: it is left out on Cygwin, where each process counts all
its pages resident and a mapping gives none back, and for a build with ASan,
whose shadow memory is resident too.
With --with-modules the oracle also runs the tests that EXTEND Apalache or Variants
(NEEDS_MODULES), which TLC can do only where it is given both.
With --strict the exit status is nonzero when the engine fails any test.
A failing test is followed by how what it printed differs from NAME.out,
or with --verbose by all it printed.
With --ir, each module of a test read from a file, and its configuration,
is built again through the IR's public calls (-ir-roundtrip) and checked
in its place: the output must be the same. A test using what the IR has
not ("Outside the IR: WHY") is counted apart by WHY; IR_KNOWN lists those
whose output differs only where text has more than the IR can say.
With --no-exec, a test that runs a process (IOExec, or gzip for IOSerialize) or reads the path of
its executable (TLCGet("config").install) is left out, for an engine that has neither, as WebAssembly.
Each run is killed past --memory MB resident (1000, or 3000 with an
oracle), pages its processes share counted once, and only as many run at once as keep to half the machine's memory.
"""
import argparse
import atexit
import difflib
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "tests/spec"

NOISE = re.compile(
    r"^(TLC2 Version|manyan version|Running |Parsing file|Semantic processing|Starting\.\.\.|"
    r"Computing initial states\.\.\.|Computed \d+ initial states|Progress\(|Checking temporal properties for|"
    r"Finished checking temporal properties|Implied-temporal checking|Finished in|"
    r"The average outdegree|  Estimates of the probability|  because two distinct states|"
    r"  calculated \(optimistic\)|  based on the actual fingerprints|Checking \d+ branches of temporal properties|"
    r"Warning: Please run the Java VM|GuardMalloc\[|Sysctl \(debug\.toggle_address_reuse\)|"
    r"Linting of module|Trace exploration spec path: |manyan: warning: with .*, one process checks the model|"
    r"manyan: warning: with .*, the coordinator checks the model alone)")
# A simulation's counts and seed, kept but for their numbers: after an
# error TLC's worker runs on until stopped, and a seed may be random.
COUNTED = re.compile(r"^(Progress: \d+ states checked|The number of states generated: |Simulation using seed )")
# TLC's warning that its heap is small depends on the machine.
LOW_MEMORY = re.compile(
    r"^Warning: Liveness checking will be extremely slow because TLC is running low on memory\.\n"
    r"Try allocating more memory to the Java pool \(heap\) in future TLC runs\.\n"
    r"(\(Use the -nowarning option to disable this warning\.\)\n)?", re.M)
NESTED = "The error occurred when TLC was evaluating the nested"
# Tests whose nested expressions, where TLC was evaluating at an error,
# Manyan does not yet give as TLC does: left out of their output, as of
# every test's before. Fixing one takes it off.
NESTED_KNOWN = {
    "checking/infinite_function_state.tla",
    "checking/temporal_constraint.tla",
    "errors/as_error_except.tla",
    "errors/constraint_numeral.tla",
    "errors/lazy_context_domain.tla",
    "errors/lazy_domain_cascade.tla",
    "errors/message_cascade.tla",
    "errors/next_non_boolean.tla",
    "errors/trace_rebuild_fails.tla",
    "liveness/dump_error_stuttering.tla",
    "liveness/error_fairness_enabled.tla",
    "liveness/error_fairness_order.tla",
    "liveness/error_initial_tableau_continue.tla",
    "liveness/error_next_replay_continue.tla",
    "liveness/error_next_replay_fingerprint_continue.tla",
    "liveness/error_next_replay.tla",
    "liveness/error_successor_compare.tla",
    "liveness/error_successor.tla",
    "liveness/fairness_subscript_error_disjunct.tla",
    "liveness/live_error_after_violation.tla",
    "parsing/fairness_subscript_call.tla",
}
# With -tool each message is framed with its code; one of noise only is left out.
FRAMED = re.compile(r"^@!@!@STARTMSG \d+:\d @!@!@\n((?:.*\n)*?)@!@!@ENDMSG \d+ @!@!@\n", re.M)
PARSE_FAILED = re.compile(r"(Error: |@!@!@STARTMSG \d+:1 @!@!@\n)Parsing or semantic analysis failed\.")


OUTPUT_LIMIT = 64 << 20
DISK_FLOOR = 4 << 30   # a run is killed once the disk it writes to has less free
DIFF_LINES = 40        # of a failing test's difference, without --verbose

# Options a test may give that the oracle cannot run: TLC reads a
# configuration only from a file whose name ends in .cfg, and has no -stack.
ORACLE_SKIPS = {"-config", "-stack", "-integers", "-validateTrace"}
# Tests that EXTEND Apalache or Variants without a copy of them beside: TLC has neither, so the
# oracle runs them only if it is given both (--with-modules, as -backend tlc gives them).
NEEDS_MODULES = {f"stdlib/{name}.tla" for name in (
    "apalache_assign", "apalache_guess", "apalache_guess_empty", "apalache_hints", "apalache_sequences",
    "variants_basic", "variants_filter", "variants_simulate", "variants_unsafe_error")}
# Tests the oracle cannot run whatever their options, and why.
NO_ORACLE = {
    "checking/dfid_second_initial.tla": "TLC gives this output only at times, picking states at random",
    "checking/coverage_step_error.tla": "TLC counts its replay of the failing step in -coverage, which Manyan leaves out (docs/manual.md)",
    "stdlib/quint_modules_apalache.tla": "TLC has Apalache's module only on apalache.jar's class path; with it TLC prints the same (checked by hand)",
    "stdlib/quint_modules_variants.tla": "TLC has Apalache's Variants only on apalache.jar's class path; with it TLC prints the same (checked by hand)",
    "modules/monolith_apalache.tla": "TLC has Apalache's module only on apalache.jar's class path",
    "stdlib/apalache_gen_warned.tla": "Manyan warns that Gen is {}, which TLC, given the module, does not",
    "stdlib/pick_successor_joined.tla": "TLC evaluates this Next again and again until its stack overflows, before it prompts",
}


# The process groups of guarded commands still running. Each is a session of
# its own, which a signal to the runner does not reach, so the runner kills
# them as it goes.
RUNNING = set()


def kill_on(number):
    """Has signal number kill RUNNING, then do what it did before: tmpdirs
    removes the run's temporary files on some."""
    before = signal.getsignal(number)
    if before in (signal.SIG_IGN, None):
        return

    def killer(number, frame):
        for group in list(RUNNING):
            try:
                os.killpg(group, signal.SIGKILL)
            except OSError:   # it ended meanwhile
                pass
        if callable(before) and before is not signal.default_int_handler:
            before(number, frame)
        else:
            signal.signal(number, signal.SIG_DFL)
            os.kill(os.getpid(), number)

    signal.signal(number, killer)


if threading.current_thread() is threading.main_thread():
    for name in ("SIGINT", "SIGTERM", "SIGHUP", "SIGALRM"):
        if getattr(signal, name, None):
            kill_on(getattr(signal, name))


def guarded(command, directory, timeout, memory, input=None, cpu=False):
    """The seconds command takes, its output and exit status, or why it was
    killed: past timeout seconds (CPU seconds when cpu is true, with a
    wall-clock ceiling), memory MB resident (with what it starts),
    OUTPUT_LIMIT bytes of output, or with DISK_FLOOR left on the disk of
    directory, as TLC spilling states can leave. input, if given, is its
    standard input."""
    start = time.perf_counter()
    try:
        process = subprocess.Popen(command, cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   stdin=None if input is None else subprocess.PIPE, start_new_session=True)
    except OSError as error:
        return 0, f"{error}\n", "error", None
    RUNNING.add(process.pid)
    chunks, size = [], [0]

    def pump():
        for chunk in iter(lambda: process.stdout.read(1 << 16), b""):
            size[0] += len(chunk)
            if size[0] <= OUTPUT_LIMIT:
                chunks.append(chunk)
    reader = threading.Thread(target=pump)
    reader.start()
    if input is not None:
        try:
            process.stdin.write(input)
            process.stdin.close()
        except BrokenPipeError:   # it ended without reading
            pass
    killed, wait, held_kb, held_at, peak_cpu = None, 0.01, 0, 0, None
    wall_limit = max(timeout * 6, 3600) if cpu else timeout
    while not finished(process, wait):
        wait = min(2 * wait, 0.25)
        over = resident(process.pid) > memory * 1024
        if over and time.perf_counter() - held_at > 1:   # held takes a while: once a second
            held_kb, held_at = held(process.pid), time.perf_counter()
        if cpu:
            used = cputime(process.pid)
            if used is not None:
                peak_cpu = used if peak_cpu is None else max(peak_cpu, used)
        if over and held_kb > memory * 1024:
            killed = f"over {memory} MB"
        elif peak_cpu is not None and peak_cpu > timeout:
            killed = f"over {timeout} s"
        elif time.perf_counter() - start > (wall_limit if peak_cpu is not None else timeout):
            killed = f"over {timeout} s"
        elif size[0] > OUTPUT_LIMIT:
            killed = f"over {OUTPUT_LIMIT >> 20} MB of output"
        elif shutil.disk_usage(directory).free < DISK_FLOOR:
            killed = f"under {DISK_FLOOR >> 30} GB of disk left"
        if killed:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except OSError:   # it ended meanwhile
                pass
            break
    process.wait()
    RUNNING.discard(process.pid)
    reader.join()
    return time.perf_counter() - start, b"".join(chunks).decode(errors="replace"), process.returncode, killed


def ps(group, field):
    """field of each process of a process group; none where ps cannot say (Cygwin)."""
    try:
        out = subprocess.run(["ps", "-o", field + "=", "-g", str(group)], capture_output=True, text=True).stdout
    except OSError:
        return []
    return [int(w) for w in out.split() if w.isdigit()]


def cputime(group):
    """The CPU seconds a process group has used, with children it waited for;
    None where the system cannot say."""
    if sys.platform.startswith("linux"):
        try:
            ticks = os.sysconf("SC_CLK_TCK")
        except (AttributeError, ValueError, OSError):
            return None
        total, read = 0, False
        for pid in ps(group, "pid"):
            try:
                fields = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
                total += sum(int(fields[i]) for i in (11, 12, 13, 14))
                read = True
            except OSError:
                pass
        return total / ticks if read else None
    if sys.platform != "darwin":
        return None
    try:
        out = subprocess.run(["ps", "-o", "time=", "-g", str(group)], capture_output=True, text=True).stdout
    except OSError:
        return None
    total, read = 0.0, False
    for line in out.splitlines():
        word = line.strip()
        if not word:
            continue
        days, _, rest = word.rpartition("-")
        seconds = 0.0
        for part in rest.split(":"):
            seconds = seconds * 60 + float(part)
        total += seconds + (float(days) * 86400 if days else 0.0)
        read = True
    return total if read else None


def resident(group):
    """The KB a process group holds resident, pages its processes share
    counted in each; on macOS those it swapped or compressed too, which
    it holds as well though they are not resident."""
    pids = ps(group, "pid")
    if sys.platform != "darwin":
        return sum(ps(group, "rss"))
    import ctypes
    libc, usage = ctypes.CDLL(None), (ctypes.c_uint64 * 12)()   # rusage_info_v0, <sys/resource.h>
    kb = 0
    for pid in pids:
        if libc.proc_pid_rusage(pid, 0, usage) == 0:
            kb += max(usage[8], usage[9]) // 1024   # resident_size, phys_footprint
    return kb


def held(group):
    """The KB a process group holds resident, pages its processes share
    counted once, as Manyan's workers share the search's: on Linux a share
    of them each, on macOS each object they map once, with what it swapped
    or compressed; elsewhere as resident counts them. Slower than
    resident."""
    pids = ps(group, "pid")
    if sys.platform.startswith("linux"):
        kb = 0
        for pid in pids:
            try:
                kb += sum(int(line.split()[1]) for line in open(f"/proc/{pid}/smaps_rollup") if line.startswith("Pss:"))
            except OSError:
                pass
        return kb
    if sys.platform != "darwin":
        return resident(group)
    import ctypes
    import resource

    class Region(ctypes.Structure):   # proc_regioninfo, <sys/proc_info.h>
        _fields_ = ([(n, ctypes.c_uint32) for n in "protection max_protection inheritance flags".split()] +
                    [("offset", ctypes.c_uint64)] +
                    [(n, ctypes.c_uint32) for n in ("behavior user_wired_count user_tag pages_resident pages_shared_now_private "
                                                    "pages_swapped_out pages_dirtied ref_count shadow_depth share_mode "
                                                    "private_pages_resident shared_pages_resident obj_id depth").split()] +
                    [("address", ctypes.c_uint64), ("size", ctypes.c_uint64)])
    libc, region, private, shared = ctypes.CDLL(None), Region(), 0, {}
    for pid in pids:
        address = 0
        while libc.proc_pidinfo(pid, 7, ctypes.c_uint64(address), ctypes.byref(region), ctypes.sizeof(region)) == ctypes.sizeof(region):
            private += region.private_pages_resident
            if region.shared_pages_resident or region.pages_swapped_out:
                shared[region.obj_id] = max(shared.get(region.obj_id, 0),
                                            region.shared_pages_resident + region.pages_swapped_out)
            address = region.address + region.size
    return (private + sum(shared.values())) * resource.getpagesize() // 1024


def finished(process, seconds):
    try:
        process.wait(seconds)
        return True
    except subprocess.TimeoutExpired:
        return False


def cgroup_limit(own="/proc/self/cgroup", root="/sys/fs/cgroup"):
    """The bytes this process's cgroup, or one above it, allows: None where
    none says (no Linux, or no limit)."""
    try:
        lines = Path(own).read_text().splitlines()
    except OSError:
        return None
    limits = []
    for _, controllers, group in (line.split(":", 2) for line in lines):
        if not controllers:   # cgroup v2
            top, name = Path(root), "memory.max"
        elif "memory" in controllers.split(","):   # v1
            top, name = Path(root) / "memory", "memory.limit_in_bytes"
        else:
            continue
        at = top / group.lstrip("/")
        for directory in [at, *at.parents]:
            try:
                limits.append(int((directory / name).read_text()))
            except (OSError, ValueError):   # no such file, or "max"
                pass
            if directory == top:
                break
    return min(limits, default=None)


def workers(memory, most=8, limit=cgroup_limit):
    """At most most runs at once, of memory MB each, within half of what the
    machine has, or the cgroup allows of it."""
    try:
        total = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    except (AttributeError, ValueError, OSError):
        return most
    allowed = limit()
    if allowed is not None:
        total = min(total, allowed)
    return max(1, min(most, (total >> 20) // 2 // memory))


def dropped(text, nested=True):
    """Whether a message's text is left out: noise, or, but with nested, where TLC was evaluating."""
    return (not nested and text.startswith(NESTED)) or all(NOISE.match(line) for line in text.splitlines())


# The estimates of a fingerprint collision, which a test with a line
# `\\* estimates` keeps: the one from the fingerprints found by its form only,
# as they are not TLC's.
ESTIMATE = re.compile(r"^  (Estimates of the probability|because two distinct states|calculated \(optimistic\)|based on the actual)")


def normalize(output, directory, traced=False, nested=True, estimates=False):
    failed = PARSE_FAILED.search(output)
    if failed:
        return failed.group(0) + "\n"
    output = LOW_MEMORY.sub("", output)
    output = FRAMED.sub(lambda m: "" if dropped(m.group(1), nested) else m.group(0), output)
    lines = []
    skipping = False
    for line in output.replace(str(directory) + "/", "").splitlines():
        if not nested and line.startswith("Error: " + NESTED):
            skipping = True
        if skipping:
            skipping = line.strip() != ""
            continue
        if traced and line.startswith("Trace exploration spec path: "):
            line = re.sub(r"_TTrace_\d+", "_TTrace_N", line)
        elif estimates and ESTIMATE.match(line):
            line = re.sub(r"(based on the actual fingerprints:  val = )(\d+\.\d+(E-?\d+)?|\.\d+)$", r"\1*", line)
        elif NOISE.match(line):
            continue
        line = re.sub(r" at \d{4}-\d\d-\d\d \d\d:\d\d:\d\d(?=\.$| \(see )", "", line)
        line = re.sub(r"(__Debugger(Module|Expr)__)\d+", r"\1N", line)
        line = re.sub(r"(_Possible(?:Module|AC_\w*)_)\d+", r"\1N", line)
        if COUNTED.match(line):
            line = re.sub(r"-?\d+", "N", line)
        if line.strip() == "" and (not lines or lines[-1] == ""):
            continue
        lines.append(line.rstrip())
    while lines and lines[-1] == "":
        lines.pop()
    return "\n".join(lines) + "\n"


def dumped(directory, options):
    """The files a run wrote in directory: dot files, each state's fingerprint
    replaced by its number, dumped states, behaviors, user output and the
    counterexample."""
    text = ""
    for dot in sorted(d for d in directory.glob("*.dot") if not d.name.endswith("_liveness.dot")):   # TLC's own, as the manual says
        ids = {}
        number = lambda m: m.group(1) + "s%d" % ids.setdefault(m.group(2), len(ids))
        text += f"--- {dot.name}\n"
        for line in dot.read_text().splitlines():
            line, rank, ranks = line.partition("{rank = same; ")   # after a label cut short too
            line = re.sub(r"(^|-> )(-?\d+)(?=[ ;])", number, line)
            if rank:   # TLC's in the order of a hash set of its fingerprints
                ranked = [re.sub(r"^()(-?\d+)$", number, s) for s in ranks[:-2].split(";")]
                line += rank + ";".join(sorted(ranked, key=lambda s: int(s[1:]))) + ";}"
            text += line + "\n"
    for written in sorted(directory.glob("*.dump")) + sorted(directory.glob("*_0_*")) + sorted(directory.glob("*.txt")):   # -dump, -simulate file=, -userFile
        text += f"--- {written.name}\n" + written.read_text()
    for i, option in enumerate(options[:-2]):
        if option == "-dumpTrace" and (directory / options[i + 2]).exists():
            text += f"--- {options[i + 2]}\n" + (directory / options[i + 2]).read_text() + "\n"
    for i, option in enumerate(options[:-1]):
        if option == "-validateReport" and (directory / options[i + 1]).exists():
            text += f"--- {options[i + 1]}\n" + (directory / options[i + 1]).read_text()
    for spec in sorted(directory.rglob("*_TTrace_*.tla")) if "-generateSpecTE" in options else []:
        written = re.sub(r"\nParsing and semantic processing .*?\n\n(?=---- MODULE)", "\n", spec.read_text(), flags=re.S)
        written = re.sub(r"Generated on .*", "Generated on D", f"--- {spec.relative_to(directory)}\n{written}\n")
        text += re.sub(r"_TTrace_\d+", "_TTrace_N", written)
    return text


def stage(path, directory):
    text = path.read_text()
    ends = list(re.finditer(r"^====+[ \t]*$", text, flags=re.M))
    config = text[ends[-1].end():].lstrip("\n") if ends else ""
    shutil.copy(path, directory / path.name)
    (directory / (path.stem + ".cfg")).write_text(config)
    files = path.with_suffix(".files")
    if files.is_dir():
        shutil.copytree(files, directory, dirs_exist_ok=True)


def options(path, oracle=False):
    """The engine options a test names on a line `\\* options: -simulate ...`;
    for TLC, those of a line `\\* oracle options: ...` if it has one, where
    its output with the test's options is its threads' timing, and never
    -strict, which asks for TLA+'s answer where TLC's differs."""
    text = path.read_text()
    found = (oracle and re.search(r"^\\\* oracle options: (.*)$", text, flags=re.M)) or \
        re.search(r"^\\\* options: (.*)$", text, flags=re.M)
    return [o for o in shlex.split(found.group(1)) if not (oracle and o in ("-strict", "-minimize"))] if found else []


def semantic(path):
    """Whether a test's expected output is the semantics' and not TLC's."""
    return re.search(r"^\\\* semantics: ", path.read_text(), flags=re.M) is not None


def cross_check(reference, expected, path):
    """What an oracle's output says of a test's expected output: nothing
    where they agree, or differ by decision (a line `\\* semantics: WHY`);
    else a note, as a decision the oracle now agrees with is stale."""
    if semantic(path):
        return ["oracle agrees, but a semantics line says it does not"] if reference == expected else []
    return [] if reference == expected else ["oracle disagrees with " + path.with_suffix(".out").name]


def place(command, options):
    """command with options: TLC takes Java's -Dk=v and -X before its class, and
    with CommunityModules does what Manyan does with -allow-io. Its
    fingerprint polynomial and seed are fixed where neither the test nor the
    command gives one, as they pick a liveness counterexample: else it differs
    from run to run."""
    if "tlc2.TLC" not in command:
        return command + options
    options = [o for o in options if o != "-allow-io"]
    options += [o for k in ("-fp", "-seed") if k not in command + options for o in (k, "0")]
    at = command.index("tlc2.TLC")
    java = [o for o in options if o.startswith(("-D", "-X"))]
    return command[:at] + java + command[at:] + [o for o in options if o not in java]


# Tests whose output through the IR differs, and why: none in a verdict, count or trace.
IR_KNOWN = {
    **{"minimize/%s.tla" % name: "-minimize names a fairness conjunct by its text, which the IR has none of"
       for name in ("disabled", "fairness", "two_properties")},
    "checking/coverage.tla": "coverage names an action by its header and a parenthesized part with its parentheses, which only text has",
    "checking/coverage_values.tla": "coverage names an action by its header and a parenthesized part with its parentheses, which only text has",
    "parsing/set_enumeration_tuple_names_tlc.tla": "SANY reads {<<a, e>> \\in S} as a bound with no expression, which only text can be read as",
}
IR_OUTSIDE = re.compile(r"^Outside the IR: (.*)$", re.M)


def one_worker(command, named):
    """command without its -workers, for a test that simulates. The passes
    with "-workers 4" hold model checking to printing what one worker prints.
    Simulation is exempt, as TLC makes no such promise: each worker generates
    num= behaviors from a seed of its own, so N workers make N times as many,
    which what is printed, counted or dumped shows. A test that means several
    workers names -workers in its own options."""
    if "-workers" not in command or not {"-simulate", "-generate"} & set(named):
        return command
    at = command.index("-workers")
    return command[:at] + command[at + 2:]


def forks(engine):
    """Whether the engine can fork its workers: a build that cannot (native
    Windows, WebAssembly) refuses -coordinator at once, saying so; one that
    can waits for workers to join, past the second given it."""
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        (Path(tmp) / "F.tla").write_text("---- MODULE F ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n")
        (Path(tmp) / "F.cfg").write_text("INIT Init\nNEXT Next\n")
        try:
            said = subprocess.run(engine + ["-coordinator", "0", "-timeout", "1", "F"], cwd=tmp, capture_output=True, timeout=30)
        except subprocess.TimeoutExpired:
            return True
        return b"needs a build that can fork" not in said.stdout + said.stderr


def run(command, path, memory):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        stage(path, directory)
        named = options(path, "tlc2.TLC" in command)
        config = [] if "-config" in named else ["-config", path.stem + ".cfg"]
        # The configuration is also the engine's standard input, a pipe for
        # `-config /dev/stdin`, but for a test that gives its own.
        given = path.with_suffix(".in")
        # A test that takes long even alone says how long a loaded machine may
        # need, in place of 300 s.
        limit = re.search(r"^\\\* seconds: (\d+)$", path.read_text(errors="replace"), re.M)
        _, output, code, killed = guarded(place(one_worker(command, named), named) + config + [path.stem], directory,
                                          int(limit[1]) if limit else 300, memory,
                                          (given if given.exists() else directory / (path.stem + ".cfg")).read_bytes())
        if killed:
            output, code = f"{killed}\n", "killed"
        nested = path.is_relative_to(SPEC) and path.relative_to(SPEC).as_posix() not in NESTED_KNOWN   # a fuzzer's: left out
        estimates = re.search(r"^\\\* estimates$", path.read_text(errors="replace"), re.M) is not None
        return normalize(output, directory, "-generateSpecTE" in named, nested, estimates) + f"exit {code}\n" + dumped(directory, named)


def metadir():
    """A fresh directory for TLC's -metadir, removed at exit."""
    meta = tempfile.mkdtemp(prefix="manyan-meta-")
    atexit.register(shutil.rmtree, meta, True)
    return meta


def oracle_command(tlc):
    return tlc.split() + ["-workers", "1", "-metadir", metadir()]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--oracle")
    parser.add_argument("--with-modules", action="store_true", help="the oracle has Apalache and Variants: run it on the tests that need them")
    parser.add_argument("--bless", action="store_true")
    parser.add_argument("--only", default="")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--memory", type=int)
    parser.add_argument("--no-exec", action="store_true")
    parser.add_argument("--ir", action="store_true")
    args = parser.parse_args()
    memory = args.memory or (3000 if args.oracle else 1000)
    engine = shlex.split(args.engine)
    if "/" in engine[0]:
        engine[0] = str(Path(engine[0]).resolve())
    if args.ir:
        engine.append("-ir-roundtrip")
    outside = {}
    tests = sorted(p for p in SPEC.rglob("*.tla") if ".files" not in str(p) and args.only in str(p)
                   and not (args.no_exec and re.search(r"\bIO(Env)?Exec|\bIO(De)?[sS]erialize\(.*TRUE\)|\.install\b", p.read_text())))

    # A line `\* needs: fork` names a test of what only forked workers do.
    forked = [p for p in tests if re.search(r"^\\\* needs: fork\b", p.read_text(), flags=re.M)]
    if forked and not forks(engine):
        tests = [p for p in tests if p not in forked]
        print(f"left out, as this build cannot fork: {', '.join(p.stem for p in forked)}")

    # A line `\* needs: shared memory` names a test of a bound on the memory workers share.
    asan = Path(engine[0]).is_file() and b"__asan_init" in Path(engine[0]).read_bytes()
    if sys.platform == "cygwin" or asan:
        counted = [p for p in tests if re.search(r"^\\\* needs: shared memory$", p.read_text(), flags=re.M)]
        tests = [p for p in tests if p not in counted]
        if counted:
            why = "ASan's shadow is resident too" if asan else "this build counts each process's resident pages"
            print(f"left out, as {why}: {', '.join(p.stem for p in counted)}")

    def check(path):
        expected_path = path.with_suffix(".out")
        notes = []
        actual = run(engine, path, memory)
        if args.bless:
            expected_path.write_text(actual)
        if not expected_path.exists():
            return path, False, ["no " + expected_path.name], ""
        expected = expected_path.read_text()
        why = IR_OUTSIDE.search(actual) if args.ir else None
        if why:   # it stops there, checking nothing
            outside.setdefault(why.group(1), []).append(path)
            return path, True, [], ""
        if actual != expected and not (args.ir and path.relative_to(SPEC).as_posix() in IR_KNOWN):
            notes.append("output differs")
        name = path.relative_to(SPEC).as_posix()
        if args.oracle and not ORACLE_SKIPS & set(options(path)) and name not in NO_ORACLE and (args.with_modules or name not in NEEDS_MODULES):
            notes += cross_check(run(oracle_command(args.oracle), path, memory), expected, path)
        shown = actual if actual != expected else ""
        if shown and not args.verbose:   # kept where the run's log is all there is: a failure may not happen again
            diff = list(difflib.unified_diff(expected.splitlines(), actual.splitlines(), expected_path.name, "printed", lineterm=""))
            shown = "\n".join(diff[:DIFF_LINES] + ["..."] * (len(diff) > DIFF_LINES))
        return path, not notes, notes, shown

    failed = 0
    chapters = {}
    # TLC unpacks its standard modules into one shared directory, so it runs alone.
    with ThreadPoolExecutor(max_workers=1 if args.oracle else workers(memory)) as pool:
        for path, ok, notes, shown in pool.map(check, tests):
            chapter = path.parent.relative_to(SPEC).as_posix()
            passed, total = chapters.get(chapter, (0, 0))
            chapters[chapter] = (passed + ok, total + 1)
            if not ok:
                failed += 1
                print("FAIL", path.relative_to(ROOT), "-", "; ".join(notes))
                if shown:
                    print(shown)
    for chapter, (passed, total) in sorted(chapters.items()):
        print(f"{chapter:24} {passed:4}/{total}")
    print(f"{'total':24} {len(tests) - failed:4}/{len(tests)}")
    for why, paths in sorted(outside.items(), key=lambda w: -len(w[1])):
        print(f"outside the IR {len(paths):4}  {why}")
    return 1 if failed and args.strict else 0


if __name__ == "__main__":
    sys.exit(main())
