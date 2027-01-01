"""A spec as one executable: the calls that build its IR, written out in C, and
linked with manyan.c, or with the manyan wheel's libmanyan.a."""

import ctypes
import hashlib
import os
import platform
import subprocess
import tempfile
from pathlib import Path

import manyan

from manyan_pyspec import build, read

FLAGS = ["-O2", "-std=c11", "-pthread"]
SOURCES = ("manyan-cli.c", "manyan.c", "manyan-std.c", "manyan-comp.c")
HEADERS = ("manyan.h", "manyan-std.h", "manyan-comp.h", "manyan-safec.h")
NOT_BUILDING = {"manyan_ir_new", "manyan_ir_free", "manyan_ir_error"}

PROGRAM = """#include <stdint.h>
#include <stdlib.h>
#include "manyan.h"
#include "manyan-std.h"

static void model(ManyanIR *ir) {
%s}

int main(int argc, char **argv) {
    char **args = malloc((argc + 2) * sizeof *args);
    ManyanIR *ir = manyan_std_init() ? NULL : manyan_ir_new(MANYAN_IR_VERSION);
    if (!args || !ir) return MANYAN_ERROR;
    for (int i = 0; i < argc; i++) args[i] = argv[i];
    args[argc] = %s, args[argc + 1] = NULL;   /* SPEC */
    model(ir);
    return manyan_check_ir_args(ir, argc + 1, args);
}
"""


def literal(value) -> str:
    """An argument of a call, as the library was given it, in C."""
    if value is None:
        return "0"
    if isinstance(value, bytes):
        return '"' + "".join(chr(b) if 32 <= b < 127 and chr(b) not in '"\\?' else f"\\{b:03o}" for b in value) + '"'
    if isinstance(value, ctypes.Array):
        of = "const char *const" if value._type_ is ctypes.c_char_p else "const ManyanNode"
        return f"({of}[]){{{', '.join(map(literal, value))}}}"
    return "INT64_MIN" if value == -2**63 else str(int(value))   # a bool is 1 or 0


class Recorder:
    """The library, noting each call that builds an IR. A node is the number of
    the calls that made it and those before, so the same calls make the same IR."""

    def __init__(self, library, calls: list[str]):
        self.library, self.calls = library, calls

    def __getattr__(self, name: str):
        f = getattr(self.library, name)
        if not name.startswith("manyan_ir_") or name in NOT_BUILDING:
            return f

        def call(ir, *args):
            self.calls.append(f"    {name}({', '.join(['ir', *map(literal, args)])});\n")
            return f(ir, *args)

        return call


def program(path: Path, model=None) -> str:
    """The C of the spec at `path`, under `model` as models() gives one."""
    calls: list[str] = []

    def recorded() -> manyan.IR:
        ir = manyan.IR()
        ir._lib = Recorder(ir._lib, calls)
        return ir

    build(read(path), path, model, new_ir=recorded)
    return PROGRAM % ("".join(calls), literal(path.stem.encode()))


def compiled(source: Path, compiler: str, flags: list[str]) -> Path:
    """source's object, kept by a hash of all that makes it."""
    version = subprocess.run([compiler, "--version"], capture_output=True, check=True).stdout
    key = hashlib.sha256()
    for part in (platform.machine().encode(), version, " ".join(flags).encode(),
                 *((source.parent / name).read_bytes() for name in (source.name, *HEADERS))):
        key.update(len(part).to_bytes(8, "little") + part)
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "manyan-pyspec"
    cache.mkdir(parents=True, exist_ok=True)
    made = cache / f"{source.stem}-{key.hexdigest()[:32]}.o"
    if not made.exists():
        with tempfile.TemporaryDirectory(dir=cache) as scratch:
            out = Path(scratch) / "o"
            subprocess.run([compiler, *flags, "-c", source, "-o", out], check=True)
            out.replace(made)
    return made


def executable(c: str, out: Path) -> None:
    """Compile a program() and link it with Manyan, statically where the system can:
    with MANYAN_SRC's sources or this checkout's, else with the manyan wheel's library."""
    sources = Path(os.environ.get("MANYAN_SRC") or Path(__file__).resolve().parents[3])
    shipped = Path(manyan.__file__).parent
    missing = [name for name in (*SOURCES, *HEADERS) if not (sources / name).is_file()]
    wheel = bool(missing) and "MANYAN_SRC" not in os.environ and (shipped / "libmanyan.a").is_file()
    if missing and not wheel:
        raise FileNotFoundError(f"no {missing[0]} in {sources}: set MANYAN_SRC to Manyan's sources")
    compiler = os.environ.get("CC", "cc")
    mac = platform.system() == "Darwin"   # no static libSystem
    if wheel:
        include, library = shipped, [shipped / "libmanyan.a"]
    else:   # main renamed, not MANYAN_NO_MAIN: the command line's options go with it
        include, library = sources, [compiled(sources / "manyan-cli.c", compiler, [*FLAGS, "-Dmain=manyan_main"]),
                                     compiled(sources / "manyan.c", compiler, FLAGS),
                                     compiled(sources / "manyan-std.c", compiler, FLAGS),
                                     compiled(sources / "manyan-comp.c", compiler, FLAGS)]
    with tempfile.TemporaryDirectory() as scratch:
        main = Path(scratch) / "spec.c"
        main.write_text(c)
        subprocess.run([compiler, *FLAGS, *([] if mac else ["-static"]), f"-I{include}", main, *library, "-lm",
                        "-Wl,-dead_strip" if mac else "-s", "-o", out], check=True)
