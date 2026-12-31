"""-jit's cache of what cc built (specs/comp-build/CompUnits.tla).

usage: jit_cache.py ENGINE

The same model checked again, with the cache, runs no cc and reports what
the engine reports; a library whose C is not the one asked for byte for byte
is not used; a cache directory others can write is not used. Exit 1 on any
failure.
"""
import os
import re
import shlex
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

COUNTS = re.compile(r"^\d+ states generated, \d+ distinct states found, \d+ states left on queue\.$", re.M)


def check(engine, work, cache, compiler, jit=True):
    """The counts the check printed and the cc calls it made, cache being the cache's directory."""
    log = work / "cc.log"
    log.unlink(missing_ok=True)
    options = dict(os.environ, MANYAN_COMP_WAIT="1", MANYAN_JIT_AFTER="0", MANYAN_JIT_CACHE=cache, MANYAN_JIT_CC=str(compiler))
    p = subprocess.run([*engine, *(["-jit"] if jit else []), "-workers", "1", "-config", "T.cfg", "T.tla"],
                       cwd=work, capture_output=True, text=True, timeout=300, env=options)
    calls = len(log.read_text().split()) if log.exists() else 0
    return COUNTS.findall(p.stdout), calls, p.returncode


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = os.path.abspath(engine[0]) if os.path.exists(engine[0]) else engine[0]
    spec = next(p for p in sorted((Path(__file__).resolve().parent / "spec").rglob("*.tla"))
                if "\\* lowered: none given up" in p.read_text())
    module, _, cfg = spec.read_text().partition("\n====\n")
    bad = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "T.tla").write_text(module.replace(f"MODULE {spec.stem}", "MODULE T") + "\n====\n")
        (work / "T.cfg").write_text(cfg)
        compiler = work / "cc.sh"   # cc, counted
        compiler.write_text(f"#!/bin/sh\necho x >> {work}/cc.log\nexec cc \"$@\"\n")
        compiler.chmod(0o755)
        cache = work / "cache"
        cache.mkdir(mode=0o700)
        want = check(engine, work, "off", compiler, jit=False)[0]

        def expect(what, got, calls_wanted):
            counts, calls, _ = got
            if not counts or counts != want:
                bad.append(f"{what}: counts {counts}, wanted {want}")
            if (calls > 0) != calls_wanted:
                bad.append(f"{what}: {calls} cc calls, wanted {'some' if calls_wanted else 'none'}")

        expect("cold cache", check(engine, work, str(cache), compiler), True)
        entries = sorted(cache.glob("*.c"))
        if not entries or not list(cache.glob("*.so")):
            bad.append("cold cache: nothing kept")
        expect("warm cache", check(engine, work, str(cache), compiler), False)
        for c in entries:   # a C that is not the one asked for
            c.write_text(c.read_text() + "/* other */\n")
        expect("other C beside the library", check(engine, work, str(cache), compiler), True)
        expect("the library made again", check(engine, work, str(cache), compiler), False)
        shared = work / "shared"
        shared.mkdir()
        shared.chmod(0o777)
        expect("a directory others can write", check(engine, work, str(shared), compiler), True)
        expect("a directory others can write, again", check(engine, work, str(shared), compiler), True)
        if any(shared.iterdir()):
            bad.append("a directory others can write: something kept")
        expect("off", check(engine, work, "off", compiler), True)
    for line in bad:
        print(f"jit cache: {line}")
    print(f"jit cache {'failed' if bad else 'ok'}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
