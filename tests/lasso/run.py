#!/usr/bin/env python3
"""Cross-checks liveness verdicts with Lasso's verified LTL checker (#278).

    python3 tests/lasso/run.py --record --tlc "java -cp tla2tools.jar tlc2.TLC"
    python3 tests/lasso/run.py ./manyan
    python3 tests/lasso/run.py --selftest

`--record` needs no Lean: it saves TLC's verdict on each property in
tlc_verdicts.json, each run with that property alone, no invariant and no
deadlock check, SYMMETRY or VIEW.

The comparison needs no TLC. `export/` (on Manyanlib's Lean) writes each
property's state graph, fairness, negation and atoms as `manyan-sem` reads
them; `check/` (on Lasso's, another version of Lean, so a program of its own)
decides it. A property is violated where Lasso finds a fair behavior against
it, or where one of the states or steps TLC checks as it finds them is (`[]P`;
`manyan-sem`'s answer, not Lasso's). That is compared with `manyan-sem`'s
tableau, with `manyan -strict` and with the TLC verdict saved.

Not part of `make test`: it builds Lasso (`lake build` in both directories).
Exit status: 0 where all that were decided agree.
"""
import argparse
import collections
import concurrent.futures
import json
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPORT = HERE / "export/.lake/build/bin/export"
CHECK = HERE / "check/.lake/build/bin/check"
SPEC = HERE.parent / "spec"
VERDICTS = HERE / "tlc_verdicts.json"

SECTIONS = ("SPECIFICATION INIT NEXT CONSTANT CONSTANTS INVARIANT INVARIANTS PROPERTY PROPERTIES CONSTRAINT CONSTRAINTS "
            "ACTION_CONSTRAINT ACTION_CONSTRAINTS SYMMETRY VIEW CHECK_DEADLOCK POSTCONDITION ALIAS").split()
DROPPED = {"INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES", "SYMMETRY", "VIEW", "CHECK_DEADLOCK", "POSTCONDITION", "ALIAS"}

# the specification of the self test: WF makes L hold, and x = 2 is reached
SELF = """---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
L == <>(x = 2)
====
"""


def sections(config):
    """[(keyword, its words)] of a configuration's text."""
    text = re.sub(r"\(\*.*?\*\)", " ", config, flags=re.S)
    text = re.sub(r"\\\*.*", "", text)
    out = []
    for word in re.findall(r'"[^"]*"|\S+', text):
        if word in SECTIONS:
            out.append((word, []))
        elif out:
            out[-1][1].append(word)
    return out


def config_of(parts, prop=None):
    """The configuration without what would hide a property's verdict, of one
    property if given, else of all."""
    kept = [(k, w) for k, w in parts if k not in DROPPED]
    props = [p for k, w in parts if k in ("PROPERTY", "PROPERTIES") for p in w]
    kept += [("PROPERTY", [prop] if prop else props)]
    return "".join(f"{k} {' '.join(w)}\n" for k, w in kept)


def stage(path, directory):
    """A test's module, its configuration and the files it needs, in directory."""
    text = path.read_text()
    ends = list(re.finditer(r"^====+[ \t]*$", text, flags=re.M))
    config = text[ends[-1].end():] if ends else ""
    shutil.copy(path, directory / path.name)
    files = path.with_suffix(".files")
    if files.is_dir():
        shutil.copytree(files, directory, dirs_exist_ok=True)
    return sections(config)


def run(command, directory, timeout):
    try:
        p = subprocess.run(command, cwd=directory, capture_output=True, text=True, errors="replace", timeout=timeout)
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        return None, ""


def export(module, directory, timeout):
    """The exporter's lines, or why there are none."""
    status, out = run([EXPORT, module, "c.cfg"], directory, timeout)
    if status == 0:
        return out, None
    why = next((line[7:] for line in out.splitlines() if line.startswith("error: ")), None)
    return None, why or ("timeout" if status is None else f"the exporter's exit status {status}")


def lasso(text, directory, timeout):
    """{property: violated, holds or skip WHY} of an export."""
    (directory / "export.txt").write_text(text)
    status, out = run([CHECK, "export.txt"], directory, timeout)
    if status != 0:
        return None
    found = (re.match(r"property (\S+) (.*)", line) for line in out.splitlines())
    return {m[1]: m[2] for m in found if m}


def blocks(text):
    """{property: (box, tableau)} of an export: true, false or unknown."""
    out, name = {}, None
    for line in text.splitlines():
        key, _, rest = line.partition(" ")
        if key == "property":
            name = rest
        elif key in ("box", "tableau"):
            out.setdefault(name, {})[key] = rest
    return out


def properties(parts):
    return [p for k, w in parts if k in ("PROPERTY", "PROPERTIES") for p in w]


def check_one(command, module, parts, name, directory, timeout):
    """(holds, violated or what else it ended with, exit status) of one property."""
    (directory / "p.cfg").write_text(config_of(parts, name))
    status, _ = run(command + ["-noGenerateSpecTE", "-workers", "1", "-deadlock", "-metadir", "md", "-config", "p.cfg", module],
                    directory, timeout)
    # 12: a []P property, which TLC checks as it finds states
    return {0: "holds", 12: "violated", 13: "violated", None: "timeout"}.get(status, f"exit {status}"), status


def record(path, args):
    """(spec, {property: TLC's verdict and exit status})."""
    out = {}
    with tempfile.TemporaryDirectory(prefix="lasso-") as tmp:
        tmp = Path(tmp)
        parts = stage(path, tmp)
        for name in properties(parts):
            said, status = check_one(shlex.split(args.tlc) + ["-fp", "0"], path.name, parts, name, tmp, args.timeout)
            out[name] = {"verdict": said, "exit": status}
    return path, out


def one(path, args, tlc):
    """(spec, [(property, kind, detail)]): kind is "agree", "skip" or "DIFF"."""
    out = []
    with tempfile.TemporaryDirectory(prefix="lasso-") as tmp:
        tmp = Path(tmp)
        parts = stage(path, tmp)
        (tmp / "c.cfg").write_text(config_of(parts))
        text, why = export(path.name, tmp, args.timeout)
        if text is None:
            return path, [("*", "skip", why)]
        answers = lasso(text, tmp, args.timeout)
        if answers is None:
            return path, [("*", "skip", "Lasso: no answer in time")]
        for name, said in blocks(text).items():
            answer, box, tableau = answers.get(name, "skip no answer"), said["box"], said["tableau"]
            if answer.startswith("skip") or box.startswith("unknown"):
                out.append((name, "skip", answer[5:] if answer.startswith("skip") else box[8:]))
                continue
            if not tableau.startswith("unknown") and (answer == "violated") != (tableau == "true"):
                out.append((name, "DIFF", f"Lasso: {answer}; manyan-sem's tableau: violated={tableau}"))
                continue
            expected = "violated" if answer == "violated" or box == "true" else "holds"
            got = [("manyan -strict", check_one([args.manyan, "-strict"], path.name, parts, name, tmp, args.timeout)[0])]
            saved = tlc.get(str(path.relative_to(SPEC)) if path.is_relative_to(SPEC) else str(path), {}).get(name)
            if saved:
                got.append(("TLC", saved["verdict"]))
            wrong = [f"{engine}: {v}" for engine, v in got if v in ("holds", "violated") and v != expected]
            others = [f"{engine}: {v}" for engine, v in got if v not in ("holds", "violated")]
            if wrong:
                out.append((name, "DIFF", f"Lasso: {expected}; " + ", ".join(wrong)))
            elif others:
                out.append((name, "skip", "no verdict from " + ", ".join(others)))
            else:
                out.append((name, "agree", expected))
    return path, out


def selftest(args):
    """The oracle can fail: each change to what it reads changes its answer."""
    with tempfile.TemporaryDirectory(prefix="lasso-") as tmp:
        tmp = Path(tmp)
        (tmp / "M.tla").write_text(SELF)
        (tmp / "c.cfg").write_text("SPECIFICATION Spec\nPROPERTY L\n")
        text, why = export("M.tla", tmp, args.timeout)
        if text is None:
            sys.exit(f"selftest: {why}")
        lines = text.splitlines()
        atom = [line for line in lines if line.startswith("atom ")]
        mutants = {
            "as exported": (text, "holds"),
            "no fairness": ("\n".join(l for l in lines if not l.startswith("fair ")), "violated"),
            "the goal never true": ("\n".join(f"atom {l.split()[1]} {'0' * len(l.split()[2])}" if l == atom[-1] else l for l in lines), "violated"),
            "no stuttering steps": ("\n".join(l for l in lines if not re.fullmatch(r"edge (\d+) \1", l)), "skip"),
        }
        failed = 0
        for name, (mutant, want) in mutants.items():
            if name == "no stuttering steps":   # the atoms' bits are by edge
                kept = [i for i, e in enumerate(l for l in lines if l.startswith("edge "))
                        if not re.fullmatch(r"edge (\d+) \1", e)]
                mutant = "\n".join(f"atom {l.split()[1]} {''.join(l.split()[2][i] for i in kept)}" if l.startswith("atom ")
                                   else l for l in mutant.splitlines())
            got = (lasso(mutant + "\n", tmp, args.timeout) or {}).get("L", "no answer")
            ok = got.startswith(want)
            failed += not ok
            print(f"{'ok  ' if ok else 'FAIL'} {name}: {got}")
    return 1 if failed else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("manyan", nargs="?")
    ap.add_argument("specs", nargs="*", type=Path, help="tests with a configuration (default: those of tests/spec)")
    ap.add_argument("--record", action="store_true", help="save TLC's verdicts, and check nothing else")
    ap.add_argument("--tlc", help="the command that runs TLC, for --record")
    ap.add_argument("--verdicts", type=Path, default=VERDICTS, help="TLC's saved verdicts")
    ap.add_argument("--revision", default="", help="TLC's revision, which --record writes down")
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return selftest(args)
    if args.record:
        if not args.tlc:
            ap.error("--record needs --tlc")
        if args.manyan:   # --record takes specs alone
            args.specs.insert(0, Path(args.manyan))
    elif not args.manyan:
        ap.error("which manyan?")
    else:
        args.manyan = str(Path(args.manyan).resolve())
    paths = args.specs or sorted(p for p in SPEC.rglob("*.tla") if ".files" not in str(p))
    paths = [p.resolve() for p in paths if re.search(r"^\s*PROPERT(Y|IES)\b", p.read_text(errors="replace"), flags=re.M)]
    if args.record:
        specs, said = {}, collections.Counter()
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            for path, result in pool.map(lambda p: record(p, args), paths):
                key = str(path.relative_to(SPEC)) if path.is_relative_to(SPEC) else str(path)
                specs[key] = result
                said.update(r["verdict"] for r in result.values())
        args.verdicts.write_text(json.dumps({"tlc": args.revision, "specs": specs}, indent=1, sort_keys=True) + "\n")
        print(f"{len(specs)} specs:", ", ".join(f"{n} {v}" for v, n in sorted(said.items())))
        return 0
    tlc = json.loads(args.verdicts.read_text())["specs"]
    total, reasons, differences = collections.Counter(), collections.Counter(), 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for path, results in pool.map(lambda p: one(p, args, tlc), paths):
            for name, kind, detail in results:
                total[kind] += 1
                if kind == "skip":
                    reasons[re.sub(r"\d+", "N", detail)[:70]] += 1
                elif kind == "DIFF":
                    differences += 1
                    print(f"DIFF {path.relative_to(SPEC) if path.is_relative_to(SPEC) else path} {name}: {detail}", flush=True)
                else:
                    total[f"agree, {detail}"] += 1
    print(f"{len(paths)} specs:", ", ".join(f"{n} {kind}" for kind, n in sorted(total.items())))
    for why, n in reasons.most_common(15):
        print(f"  skipped {n}: {why}")
    return 1 if differences else 0


if __name__ == "__main__":
    sys.exit(main())
