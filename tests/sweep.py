"""Each model of a tlaplus/Examples checkout under two manyan builds, for a
few seconds each: the models whose exit or error lines differ.

usage: sweep.py NEW OLD EXAMPLES [--seconds S] [--jobs J]

A change to what Manyan accepts or refuses runs it (by hand, the sweep
workflow): a model that one refuses and the other does not shows here.
Exits 1 if one differs."""
import argparse, os, re, resource, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def limit():   # 3 GB, where the system takes the limit (Linux does, macOS not)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))
    except (ValueError, OSError):
        pass


def start(engine, cfg, seconds):
    """engine's exit and Error lines on cfg's model, past seconds a timeout."""
    with tempfile.TemporaryDirectory() as meta:
        try:
            p = subprocess.run([engine, "-metadir", meta, "-config", cfg.name, cfg.stem], cwd=cfg.parent, capture_output=True,
                               text=True, errors="replace", timeout=seconds, preexec_fn=limit)
        except subprocess.TimeoutExpired:
            return "timeout"
    return f"exit {p.returncode} " + " | ".join(re.findall(r"^Error.*", p.stdout + p.stderr, re.M)[:2])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("new"), ap.add_argument("old"), ap.add_argument("examples", type=Path)
    ap.add_argument("--seconds", type=float, default=10), ap.add_argument("--jobs", type=int, default=os.cpu_count())
    a = ap.parse_args()
    new, old = str(Path(a.new).resolve()), str(Path(a.old).resolve())
    models = sorted(c for c in a.examples.rglob("*.cfg") if c.with_suffix(".tla").exists())
    with ThreadPoolExecutor(a.jobs) as pool:
        got = list(pool.map(lambda c: (c, start(new, c, a.seconds), start(old, c, a.seconds)), models))
    differ = [(c, n, o) for c, n, o in got if n != o and "timeout" not in (n, o)]
    for c, n, o in differ:
        print(f"{c.relative_to(a.examples)}\n  new: {n}\n  old: {o}")
    print(f"sweep: {len(models)} models, {len(differ)} differ, {sum('timeout' in (n, o) for _, n, o in got)} timed out")
    sys.exit(1 if differ else 0)


if __name__ == "__main__":
    main()
