"""Quint's `verify` through Manyan's endpoint (docs/quint-routing.md,
specs/quint-routing): each row is a `quint verify` command, run straight, as
Quint runs its own Apalache, and through `manyan -quint-server -backend NAME`
for each checker. A cell is equal when Quint reads the same verdict (ok,
violation or failure) with the same exit status, and the same trace where there is a
violation, state for state, unless it is a lasso or a random run.

usage: quint_route.py MANYAN [--quint QUINT] [--backends A,B,...] [--rows A,B,...]

It needs the network (Quint's Apalache, the checkers) and quint on PATH, so it
is not part of `make test`. It prints the table and, per checker, the count of
equal cells.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent / "quint"
BACKENDS = ["apalache", "manyan", "tlc", "tlc-rs", "bbcvc-tla-rs"]

# name, Quint's arguments, what it asks on standard input
ROWS = [
    ("violate", "violateOnFive.qnt --invariant inv", ""),
    ("maxsteps-apa", "violateOnFive.qnt --invariant inv --max-steps 3", ""),
    ("pass", "properties.qnt --main properties --max-steps 3 --invariant nonNegative", ""),
    ("initstep", "defaultOpNames.qnt --init myInit --step myStep", ""),
    ("invariants", "properties.qnt --main properties --max-steps 3 --invariants nonNegative belowFive", ""),
    ("noinv", "violateOnFive.qnt --no-invariant", ""),
    ("deadlock", "deadlock.qnt", ""),
    ("temporal-ok", "temporalTest.qnt --temporal eventuallyOne", "y\n"),
    ("temporal-bad", "temporalTest.qnt --temporal eventuallyZero", "y\n"),
    ("inductive", "inductive.qnt --invariant inv --inductive-invariant n.in(0.to(2))", ""),
    ("random", "violateOnFive.qnt --invariant inv --random-transitions", ""),
    ("outitf", "violateOnFive.qnt --invariant inv --out-itf {tmp}/out.itf.json", ""),
    ("observation", "properties.qnt --main properties --max-steps 3 --observation two", ""),
    ("apa-config", "deadlock.qnt --apalache-config apa.json", ""),
    ("endpoint", "violateOnFive.qnt --invariant inv", ""),
    ("ex-binsearch", "binsearch.qnt --main BinSearch --invariant Postcondition", ""),
    ("ex-booleans", "booleans.qnt --invariant inv", ""),
    ("maxsteps-4", "violateOnFive.qnt --invariant inv --max-steps 4", ""),
    ("maxsteps-5", "violateOnFive.qnt --invariant inv --max-steps 5", ""),
    ("structures", "structures.qnt --invariant inv", ""),
    ("sumtype", "sumtype.qnt --invariant inv", ""),
    ("choice", "choice.qnt --invariant inv", ""),
    ("ring", "ring.qnt --invariant inv", ""),
    ("ring-ok", "ring.qnt --invariant typeOk --max-steps 6", ""),
]
# their traces depend on the checker: a lasso's shape, a random run, the choice of nondet
LASSO = {"temporal-bad", "observation", "random", "choice", "ring"}


def quint(cmd, args, stdin, endpoint, tmp):
    """What Quint reads: its verdict, exit status and its trace."""
    args = args.format(tmp=tmp).split()
    line = [cmd, "verify", *args, "--server-endpoint", endpoint]
    p = subprocess.run(line, input=stdin, capture_output=True, text=True, cwd=tmp, timeout=600)
    out = p.stdout + p.stderr
    verdict = "ok" if "[ok]" in out else "violation" if "[violation]" in out else "failure"
    trace = re.search(r"An example execution:\n(.*?)\n\[(?:violation|observed)\]", out, re.S)
    return verdict, p.returncode, " ".join(trace.group(1).split()) if trace else "", out


def serve(manyan, backend):
    p = subprocess.Popen([manyan, "-quint-server", "-backend", backend, "-port", "0"], stdout=subprocess.PIPE, text=True)
    line = p.stdout.readline()
    m = re.search(r"127\.0\.0\.1:(\d+)", line)
    if not m:
        p.kill()
        raise SystemExit(f"no endpoint from {backend}: {line!r}")
    return p, f"localhost:{m.group(1)}"


def missing(manyan):
    """A checker that is not there is an error before the endpoint opens, never a pass."""
    p = subprocess.run([manyan, "-quint-server", "-backend", "tlc@99.99.99"], capture_output=True, text=True, timeout=300)
    assert p.returncode == 255 and "99.99.99" in p.stderr and "endpoint" not in p.stdout, (p.returncode, p.stdout, p.stderr)
    print("missing checker: exit 255")


def free_port():
    import socket
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def equal(name, straight, through):
    (v, code, trace, _), (w, wcode, wtrace, _) = straight, through
    if (v, code) != (w, wcode):
        return False
    return v != "violation" or (bool(wtrace) if name in LASSO else trace == wtrace)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manyan")
    ap.add_argument("--quint", default="quint")
    ap.add_argument("--backends", default=",".join(BACKENDS))
    ap.add_argument("--rows", default="")
    a = ap.parse_args()
    manyan = os.path.abspath(a.manyan)
    missing(manyan)
    rows = [r for r in ROWS if not a.rows or r[0] in a.rows.split(",")]
    tmp = tempfile.mkdtemp()
    shutil.copytree(HERE, tmp, dirs_exist_ok=True)   # Apalache writes _apalache-out where it runs
    straight = {}
    for name, args, stdin in rows:
        straight[name] = quint(a.quint, args, stdin, f"localhost:{free_port()}", tmp)
        print(f"{name}: straight {straight[name][:2]}", flush=True)
    count = {}
    for backend in a.backends.split(","):
        server, endpoint = serve(manyan, backend)
        try:
            for name, args, stdin in rows:
                got = quint(a.quint, args, stdin, endpoint, tmp)
                ok = equal(name, straight[name], got)
                count[backend] = count.get(backend, 0) + ok
                print(f"{name} {backend}: {'=' if ok else 'DIFFERS'} {got[:2]}", flush=True)
                if not ok and os.environ.get("VERBOSE"):
                    print(got[3][-1500:])
        finally:
            server.terminate()
            server.wait()
    shutil.rmtree(tmp)
    for backend, n in count.items():
        print(f"{backend}: {n} of {len(rows)}")


if __name__ == "__main__":
    sys.exit(main())
