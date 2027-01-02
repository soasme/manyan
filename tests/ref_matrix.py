#!/usr/bin/env python3
"""lean/verification.json, and the tables in lean/README.md, from the compiled library.

  python3 tests/ref_matrix.py            write both
  python3 tests/ref_matrix.py --check    exit 1 if either is not what writing would give, and say how long it took

lean/verification.claims.json says, of each construct and subsystem, which theorems
back it and what they leave out. This script reads each theorem from the built Manyanlib
(`lake build Manyanlib Manyanlib.Ref.Audit`) through lean/tools/Facts.lean: its file and
line, the axioms it rests on, the modules its statement reaches through definitions, the
`partial` functions it reaches, a hash of its statement. It adds the size and hash of the
trusted files and what tests/ref/proofs.out says. A claimed theorem that is not in the
library is an error. Run from the repository root; `lean` is on PATH."""
import hashlib, json, os, re, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLAIMS, OUT, DOC = ROOT / "lean/verification.claims.json", ROOT / "lean/verification.json", ROOT / "lean/README.md"
LOGIC, TDEN, OLD, LTL = "Manyanlib.Ref.Spec.Logic", "Manyanlib.Ref.Spec.Temporal", "Manyanlib.Ref.Fragment", "Manyanlib.Ref.Behavior"
SHORT = {"Specified": "S", "Implemented": "I", "Tested": "T", "Differentially tested": "D", "Soundness proved": "P",
         "Completeness proved under explicit assumptions": "C", "Termination proved": "Tm", "End-to-end verified": "E"}
MARK = {"yes": "yes", "partial": "part", "no": "-"}


def audit_names():
    """The names the #assert_axioms commands of lean/Manyanlib/Ref/Audit.lean list."""
    names, lines, i = [], (ROOT / "lean/Manyanlib/Ref/Audit.lean").read_text().split("\n"), 0
    while i < len(lines):
        if lines[i].startswith("#assert_axioms"):
            body = lines[i][len("#assert_axioms"):]
            i += 1
            while i < len(lines) and lines[i].startswith("  "):
                body += " " + lines[i]
                i += 1
            names += body.split()
        else:
            i += 1
    return names


def facts(names, only_exist):
    """What lean/tools/Facts.lean says of these names, in one run; of `only_exist`, that they exist."""
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "facts.json"
        subprocess.run(["lean", "--run", "lean/tools/Facts.lean", str(out), *names, *("?" + n for n in only_exist)], cwd=ROOT, env=env, check=True)
        return json.loads(out.read_text())


def theorem_row(f, audit):
    mods = set(f["statementModules"])
    against = ("Spec.Model.den" if LOGIC in mods else "Ref only") + (", tden" if TDEN in mods else ", Ref.Ltl" if LTL in mods else "")
    return {"name": f["name"], "at": "lean/" + f["module"].replace(".", "/") + f".lean:{f['line']}", "kind": f["kind"],
            "axioms": f["axioms"], "inAudit": f["name"] in audit, "statementHash": f["statementHash"],
            "statedAgainst": against + (", older den (Ref/Fragment.lean)" if OLD in mods else ""),
            "partialFunctions": f["partialFunctions"]}


def proofs_out():
    """What the lines of tests/ref/proofs.out say, counted by what their theorem is about."""
    c = dict.fromkeys(["proved as written", "proved of the flattened or rewritten module", "not proved", "undefined", "unknown",
                       "error", "of the proved lines, properties against tden (tsem)",
                       "of the proved lines, properties against toLtl and Ref.Ltl.Sat"], 0)
    for l in (ROOT / "tests/ref/proofs.out").read_text().split("\n"):
        if not re.match(r"(invariant|property|assumption|deadlock)\b|(undefined|unknown|error)\b", l):
            continue
        if " not proved" in l:
            c["not proved"] += 1
        elif m := re.match(r"(undefined|unknown|error)\b", l):
            c[m[1]] += 1
        else:
            c["proved as written" if "proved as written" in l else "proved of the flattened or rewritten module"] += 1
            if "(tsem" in l:
                c["of the proved lines, properties against tden (tsem)"] += 1
            elif l.startswith("property "):
                c["of the proved lines, properties against toLtl and Ref.Ltl.Sat"] += 1
    return c


def build():
    claims = json.loads(CLAIMS.read_text())
    audit = audit_names()
    entries = claims["constructs"] + claims["subsystems"]
    wanted = sorted({t for e in entries for t in e["theorems"]})
    listed = sorted(set(audit) - set(wanted))
    got = facts(wanted, listed)
    by_name = dict(zip(wanted + listed, got["declarations"]))   # Facts answers in the order asked

    def find(t):
        return by_name[t] if by_name[t]["found"] else None

    missing = [t for t in wanted if find(t) is None]
    if missing:
        sys.exit("not in the library: " + ", ".join(missing))
    in_audit = {f["name"] for a in audit if (f := find(a))}
    rows = []
    for e in entries:
        r = {k: e[k] for k in ("id", "name", "group", "levels", "fragment", "limits") if k in e}
        r["theorems"] = [theorem_row(find(t), in_audit) for t in e["theorems"]]
        rows.append(r)
    files = []
    for tf in claims["trustedFiles"]:
        b = (ROOT / tf["path"]).read_bytes()
        files.append({**tf, "lines": b.count(b"\n"), "sha256": hashlib.sha256(b).hexdigest()})
    counts = {g: {l: {v: sum(1 for e in claims[g] if e["levels"].get(l) == v) for v in MARK} for l in claims["levels"]}
              for g in ("constructs", "subsystems")}
    return {"lean": (ROOT / "lean-toolchain").read_text().strip(), "levels": claims["levels"], "values": claims["values"],
            "defaults": claims["defaults"], "library": {**got["library"], "auditTheorems": len(in_audit), "auditNames": len(set(audit))},
            "trustedFiles": files, "proofsOut": proofs_out(), "levelCounts": counts, "entries": rows}


def trusted_table(doc):
    out = ["| File | Lines | What it is |", "|---|--:|---|"]
    out += [f"| `{f['path'].removeprefix('lean/')}` | {f['lines']} | {f['role']} |" for f in doc["trustedFiles"]]
    out.append(f"| Total | {sum(f['lines'] for f in doc['trustedFiles'])} | |")
    return "\n".join(out)


def stated(e):
    """How many of an entry's theorems are stated against Spec.Model.den, and how many of those against tden."""
    t = e["theorems"]
    return sum(x["statedAgainst"].startswith("Spec.Model.den") for x in t), sum("tden" in x["statedAgainst"] for x in t), len(t)


def matrix_table(doc):
    head = " | ".join(SHORT.values())
    sep = "---|" * len(SHORT)
    out = [f"| Row | Construct | Headline theorem | Theorems | Against Spec.Model | {head} |", "|---|---|---|--:|--:|" + sep]
    for e in doc["entries"]:
        if e["group"] != "subsystem":
            spec, _, n = stated(e)
            out.append(f"| {e['id']} | {e['name'].replace('|', chr(92) + '|')} | `{e['theorems'][0]['name'].replace('Manyanlib.Ref.', '')}` | {n} | {spec} | "
                       + " | ".join(MARK[e["levels"][l]] for l in SHORT) + " |")
    out += ["", f"| Subsystem | Theorems | Against Spec.Model | Against tden | {head} |", "|---|--:|--:|--:|" + sep]
    for e in doc["entries"]:
        if e["group"] == "subsystem":
            spec, tden, n = stated(e)
            out.append(f"| {e['name']} | {n} | {spec} | {tden} | " + " | ".join(MARK[e["levels"][l]] for l in SHORT) + " |")
    for group in ("constructs", "subsystems"):
        out += ["", f"| Level, of the {group} | yes | part | none |", "|---|--:|--:|--:|"]
        out += [f"| {SHORT[l]}, {l} | " + " | ".join(str(doc["levelCounts"][group][l][v]) for v in MARK) + " |" for l in SHORT]
    return "\n".join(out)


REGIONS = {"trusted": trusted_table, "matrix": matrix_table}


def main():
    start = time.time()
    doc = build()
    text = json.dumps(doc, indent=1, ensure_ascii=False, sort_keys=True) + "\n"
    page = DOC.read_text()
    for name, fn in REGIONS.items():
        b, e = f"<!-- {name}:begin -->", f"<!-- {name}:end -->"
        if b not in page or e not in page:
            sys.exit(f"{DOC.name} has no {b} and {e}")
        page = re.sub(re.escape(b) + ".*?" + re.escape(e), lambda m: b + "\n" + fn(doc) + "\n" + e, page, flags=re.S)
    if "--check" in sys.argv:
        stale = [p.name for p, want in ((OUT, text), (DOC, page)) if not p.exists() or p.read_text() != want]
        if stale:
            sys.exit("out of date: " + ", ".join(stale) + " (run python3 tests/ref_matrix.py)")
        print(f"ref_matrix: up to date, {time.time() - start:.1f} s")
        return
    OUT.write_text(text)
    DOC.write_text(page)


main()
