"""metamorphic_live.py ENGINE [--only SUBSTRING]

The liveness checker against itself, on each test of tests/spec that has
fairness and a PROPERTY: rewrites of the model whose verdict is known from
the model's own.

  defined   WF_v(A), SF_v(A) written out as their definitions: the same verdict
  workers   4 workers: the same verdict
  weaker    the specification's SF as WF, then no fairness: a violation stays one
  stronger  the specification's WF as SF: a property that holds still does

A verdict is the exit status: 0 the properties hold, 12 or 13 one is violated
(12 where the step or state alone shows it). A rewrite the checker refuses,
as TLC would, or that meets an evaluation error has none and is not counted.
Exits 1 where a rewrite's verdict is not the one known."""
import argparse, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

HOLDS, VIOLATED = 0, 13
NO_VERDICT = {75, 150, 151, 255}


def verdict(status):
    return VIOLATED if status == 12 else status


def fairness(text):
    """Each WF_v(A) and SF_v(A) of text: (start, end, W or S, v, A)."""
    found = []
    for m in re.finditer(r"\b([WS])F_", text):
        sub = re.compile(r"<<[^<>]*>>|\w+(?:!\w+)*").match(text, m.end())
        opening = re.compile(r"\s*\(").match(text, sub.end()) if sub else None
        if not opening:
            continue
        depth = 1
        for end in range(opening.end(), len(text)):
            depth += {"(": 1, ")": -1}.get(text[end], 0)
            if not depth:
                found.append((m.start(), end + 1, m.group(1), sub.group(), text[opening.end():end]))
                break
    return found


def rewrite(text, spans, new):
    for start, end, *rest in reversed(spans):
        text = text[:start] + new(text[start:end], *rest) + text[end:]
    return text


def defined(_, kind, v, action):
    step = f"<<({action})>>_{v}"
    enabled = "<>[]" if kind == "W" else "[]<>"
    return f"({enabled}(ENABLED {step}) => []<>{step})"


def assumed(text, config):
    """The fairness of text that only the specification reaches, none of it
    also reached from a property: weakening it only adds behaviors."""
    heads = list(re.finditer(r"^(\w+)(?:\([^)\n]*\))?[ \t]*==", text, re.M))
    body = {h.group(1): (h.start(), heads[i + 1].start() if i + 1 < len(heads) else len(text))
            for i, h in enumerate(heads)}

    def reached(keyword):
        todo = [n for block in re.findall(rf"^\s*{keyword}\b((?:\s+(?!(?:INIT|NEXT|INVARIANT|CONSTANT|CHECK|CONSTRAINT|SPEC|PROP)\w*)\w+)+)",
                                          config, re.M) for n in block.split()]
        seen = set()
        while todo:
            name = todo.pop()
            if name in body and name not in seen:
                seen.add(name)
                todo += re.findall(r"\w+", text[slice(*body[name])])
        return [body[n] for n in seen]

    spec, props = reached("SPECIFICATION"), reached("PROPERT(?:Y|IES)")
    within = lambda s, blocks: any(a <= s < b for a, b in blocks)
    return [f for f in fairness(text) if within(f[0], spec) and not within(f[0], props)]


def check(engine, path, scratch, module, config, workers=1):
    """The verdict of the test at path with this module and configuration."""
    where = Path(tempfile.mkdtemp(dir=scratch))
    for other in path.parent.glob("*.tla"):
        shutil.copy(other, where)
    (where / path.name).write_text(module + "\n====\n")
    (where / path.with_suffix(".cfg").name).write_text(config)
    options = re.search(r"^\\\* options: (.*)$", module, re.M)
    command = [engine, *(options.group(1).split() if options else []), "-workers", str(workers), "-noTE", path.name]
    try:
        return verdict(subprocess.run(command, cwd=where, capture_output=True, timeout=120).returncode)
    except subprocess.TimeoutExpired:
        return None


def relations(engine, path, scratch):
    """The relations tried on path, and those that fail."""
    text = path.read_text()
    model, sep, config = text.partition("\n====\n")
    if not sep or not fairness(model) or not re.search(r"^\s*PROPERT(Y|IES)\b", config, re.M):
        return 0, []
    if re.search(r"^\\\* options:.*-(workers|simulate|generate|dfid|symbolic|coverage|dump|loadTrace|validateTrace|checkpoint|coordinator)", model, re.M):
        return 0, []
    base = check(engine, path, scratch, model, config)
    if base not in (HOLDS, VIOLATED):
        return 0, []
    spec = assumed(model, config)
    weak = [f for f in spec if f[2] == "W"]
    strong = [f for f in spec if f[2] == "S"]
    cases = [("defined", rewrite(model, fairness(model), defined), 1, base),
             ("workers", model, 4, base)]
    if base == VIOLATED and strong:
        cases.append(("weaker: SF as WF", rewrite(model, strong, lambda s, *_: "WF" + s[2:]), 1, VIOLATED))
    if base == VIOLATED and spec:
        cases.append(("weaker: no fairness", rewrite(model, spec, lambda *_: "TRUE"), 1, VIOLATED))
    if base == HOLDS and weak:
        cases.append(("stronger: WF as SF", rewrite(model, weak, lambda s, *_: "SF" + s[2:]), 1, HOLDS))
    failed, tried = [], 0
    for name, module, workers, want in cases:
        got = check(engine, path, scratch, module, config, workers)
        if got in NO_VERDICT or got is None:
            continue
        tried += 1
        if got != want:
            failed.append(f"{path}: {name}: exit {got}, not {want} (the model itself: {base})")
    return tried, failed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("engine")
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    engine = str(Path(args.engine).resolve())
    spec = Path(__file__).resolve().parent / "spec"
    paths = [p for p in sorted(spec.glob("*/*.tla")) if args.only in str(p)]
    with tempfile.TemporaryDirectory() as scratch, ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda p: relations(engine, p, scratch), paths))
    failed = [f for _, fs in results for f in fs]
    for f in failed:
        print("FAIL", f)
    tried = sum(n for n, _ in results)
    print(f"{tried - len(failed)}/{tried} relations hold, on {sum(1 for n, _ in results if n)} models")
    return 1 if failed or not tried else 0


if __name__ == "__main__":
    sys.exit(main())
