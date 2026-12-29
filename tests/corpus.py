#!/usr/bin/env python3
"""The value corpus: thousands of expressions over the operators of the
standard modules and CommunityModules, each with the exit status and the
output TLC a121004 gave, checked against Manyan without Java.

A line of tests/corpus/*.jsonl is one case: a module that EXTENDS its
operator's module and has one ASSUME PrintT(<<"v", expr>>). `out` is what
is printed before the check's own lines; `error`, TLC's error report, is
there where Manyan gives it word for word. A case where Manyan differs
from TLC has `known`, its reason and Manyan's answer: it passes with that
answer or with TLC's, which says the difference is gone.

usage: corpus.py MANYAN [--community DIR] [--only TEXT] [-j N]
       corpus.py MANYAN --record --oracle "java -cp ... tlc2.TLC"
"""
import argparse, json, os, pathlib, re, shlex, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import tmpdirs  # noqa: E402,F401  (#1744)

CORPUS = pathlib.Path(__file__).resolve().parent / "corpus"
HEADER = re.compile(r"^(manyan version|TLC2 Version|Running |Parsing file|Semantic processing|Starting\.\.\.|"
                    r"Linting|Warning: Please run|\(Use the -nowarning)")
CHECK = re.compile(r"^(Computing initial|Finished computing|Finished in|Error:|\*\*\*)")
AFTER = re.compile(r"^(Finished |\d+ states generated|The depth|The average)")


def answer(status, text):
    """The exit status, what is printed before the check, and the error report."""
    lines = [line for line in text.splitlines() if not HEADER.match(line)]
    end = next((i for i, line in enumerate(lines) if CHECK.match(line)), len(lines))
    out, error = lines[:end], []
    if status and status != 150:   # a parse error's words are each parser's own
        for line in lines[end:]:
            if AFTER.match(line):
                break
            error.append(line)
    return {"exit": status, "out": [] if status == 150 else out, "error": "\n".join(error)}


def run(case, command, community, extra):
    with tempfile.TemporaryDirectory(prefix="corpus-") as d:
        for module in community.glob("*.tla"):
            os.symlink(module.resolve(), os.path.join(d, module.name))
        extends = ["Integers", "Sequences", "FiniteSets", "TLC"]
        if case["module"] not in extends:
            extends.append(case["module"])
        define = "X == 42\n" if "TLCEvalDefinition" in case["expr"] else ""
        pathlib.Path(d, "Case.tla").write_text(
            f"---- MODULE Case ----\nEXTENDS {', '.join(extends)}\n{define}"
            f"ASSUME PrintT(<<\"v\", {case['expr']}>>)\n====\n", encoding="utf-8")
        pathlib.Path(d, "Case.cfg").write_text("")
        argv = command + extra + case.get("options", []) + ["-workers", "1", "Case"]
        try:
            p = subprocess.run(argv, cwd=d, stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
        except subprocess.TimeoutExpired:
            return {"exit": "timeout", "out": [], "error": ""}
        text = p.stdout.decode("utf-8", "replace").replace(os.path.realpath(d) + "/", "").replace(d + "/", "")
        return answer(p.returncode, text)


def agrees(got, want):
    return got["exit"] == want["exit"] and got["out"] == want["out"] and \
        ("error" not in want or got["error"] == want["error"])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("manyan")
    ap.add_argument("--community", default=".obj/community", type=pathlib.Path, help="CommunityModules' .tla files")
    ap.add_argument("--only", help="the cases whose module, operator or expression has this text")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--record", action="store_true", help="rewrite the expected answers from --oracle")
    ap.add_argument("--oracle", help="TLC's command line")
    args = ap.parse_args()
    if args.record and not args.oracle:
        ap.error("--record needs --oracle")
    if not list(args.community.glob("*.tla")):
        ap.error(f"no modules in {args.community}")
    manyan = [os.path.abspath(args.manyan)]
    passed = failed = known = gone = 0
    for path in sorted(CORPUS.glob("*.jsonl")):
        cases = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
        chosen = [c for c in cases if not args.only or
                  any(args.only in c[k] for k in ("module", "op", "expr"))]
        with ThreadPoolExecutor(args.jobs) as pool:
            if args.record:   # TLC takes no -allow-io
                command = shlex.split(args.oracle)
                got = pool.map(lambda c: run({**c, "options": [o for o in c.get("options", []) if o != "-allow-io"]},
                                             command, args.community, []), chosen)
            else:
                got = pool.map(lambda c: run(c, manyan, args.community, []), chosen)
            for case, a in zip(chosen, got):
                if args.record:
                    case.update({k: a[k] for k in ("exit", "out")})
                    if "error" in case:
                        case["error"] = a["error"]
                elif agrees(a, case):
                    passed += 1
                    if "known" in case:
                        gone += 1
                        print(f"now as TLC, drop its `known`: {case['module']}: {case['expr']}")
                elif "known" in case and agrees(a, case["known"]):
                    known += 1
                else:
                    failed += 1
                    print(f"FAIL {path.name}: {case['module']}: {case['expr']}\n  expected {json.dumps({k: case[k] for k in ('exit', 'out')})}"
                          f"\n  got      {json.dumps(a)}")
        if args.record:
            path.write_text("".join(json.dumps(c, ensure_ascii=False) + "\n" for c in cases), encoding="utf-8")
    if not args.record:
        print(f"{passed} as TLC ({gone} of them marked known), {known} known differences, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
