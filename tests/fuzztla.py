"""FuzzTLA (tlaplus/fuzztla) against Manyan, TLC the oracle.

  campaign HOW CORPUS --minutes M [--base DIR]  one FuzzTLA campaign; HOW is pbt, gbt, mt or mt-temporal
  find CORPUS --out FILE     what differs, reproduced from the command line and minimised
  file FILE... [--create]    open an issue for each new one; without --create, only print them
  prune CORPUS               keep of a corpus what an mt campaign adopts
  regress                    FuzzTLA's Manyan findings, but the known open, agree with TLC

--fuzztla is FuzzTLA's checkout, built (make package) except for regress.
.github/workflows/fuzztla.yml runs all of them."""
import argparse, json, os, re, signal, subprocess, sys, tempfile, time
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

LABELS = ("fuzztla", "bug")
# Tests of FuzzTLA's Manyan findings that fail, each with its issue.
# #171: TLC overflows Java's stack on the deep CHOOSE chain and exits 255.
STILL_OPEN = {"manyan-035-" + v for v in ("repro", "v2", "v3", "v4", "v5", "v6", "v7")}


def config_set(text, table, key, value):
    text, n = re.subn(r"(?ms)^(\[%s\]\n(?:(?!^\[).)*?^%s = )[^\n]*" % (re.escape(table), key),
                      lambda m: m.group(1) + value, text)
    assert n == 1, "no %s in [%s]" % (key, table)
    return text


def seeds(corpus):
    """The [seeds] table of a corpus's configuration, without its comments."""
    table = re.search(r"(?ms)^\[seeds\]\n(.*?)^\[", (corpus / "config.toml").read_text()).group(1)
    return ", ".join(line for line in table.splitlines() if line and not line.startswith("#"))


def campaign(a):
    fz, corpus = a.fuzztla, a.corpus.resolve()
    how, temporal = a.how.split("-")[0], a.how.endswith("-temporal")
    init = [fz / "bin/fuzztla", "init", "--how=" + how, "--corpus", corpus, "--generic", fz / "generic/manyan.toml",
            "--tool", "tla2tools=%s" % a.tlc.resolve()]
    if a.base and (a.base / "config.toml").is_file():
        (a.base / ".work").mkdir(exist_ok=True)
        # The base carries the tools of its own run: give it today's.
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([*init[:2], "--how=pbt", "--corpus", tmp + "/c", *init[5:]], check=True)
            subprocess.run(["rm", "-rf", a.base / "tools"], check=True)
            subprocess.run(["cp", "-R", tmp + "/c/tools", a.base / "tools"], check=True)
        init += ["--base-corpus", a.base.resolve()]
    subprocess.run(init + ["--temporal"] * temporal, check=True)
    cpus = os.cpu_count()
    path = corpus / "config.toml"
    text = path.read_text()
    text = config_set(text, "workflow", "max_entries", "1000000")
    text = config_set(text, "mutator", "generation_size", "200")
    text = config_set(text, "workflow.generic", "workers", str(cpus))
    # No systemd user manager on a runner: Manyan limits itself instead.
    text = config_set(text, "workflow.generic", "max_heap_mb", "0")
    text = config_set(text, "generic", "arguments", json.dumps(
        ["-memory", "2G", "-workers", "1", "-deadlock", "-config", "{config}", "{module}"]))
    text = config_set(text, "workflow.tlc", "max_heap_mb", "1024")
    databases = [str(fz.resolve() / "signatures" / n) for n in ("all-defects.toml", "manyan-defects.toml")]
    text = config_set(text, "workflow.inputs", "known_defects", json.dumps(databases))
    path.write_text(text)
    print("seeds:", seeds(corpus), flush=True)
    run = subprocess.Popen([fz / "bin/fuzztla", "run", "--corpus", corpus, "--max-cpus=%d" % cpus],
                           start_new_session=True)
    try:
        code = run.wait(a.minutes * 60)
    except subprocess.TimeoutExpired:
        # An interrupted run saves its corpus.
        os.killpg(run.pid, signal.SIGINT)
        try:
            run.wait(300)
        except subprocess.TimeoutExpired:
            os.killpg(run.pid, signal.SIGKILL)
        code = 0
    judged = sum(1 for _ in corpus.glob("0[34]*/*.cbor"))
    print("%d entries judged by both checkers" % judged)
    if code or not judged:
        sys.exit("the campaign failed (exit %s)" % code)


def prune(a):
    keep = set(sorted(a.corpus.glob("04quality-pass/*.cbor"), key=os.path.getmtime)[-500:])
    for f in a.corpus.glob("[0-9]*/*"):
        if f not in keep:
            f.unlink()
    subprocess.run(["rm", "-rf", a.corpus / "tools"], check=True)


class Checkers:
    def __init__(self, fz, manyan, tlc):
        self.manyan, self.tlc = str(manyan.resolve()), str(tlc.resolve())
        self.libraries = [p for p in (fz / "src/main/resources/tla2sany/StandardModules/Apalache.tla",
                                      fz / "src/main/resources/tla2sany/StandardModules/Variants.tla",
                                      fz / "libraries/recursion/RecursionTLC.tla") if p.is_file()]

    def directory(self, name, module, cfg):
        tmp = tempfile.TemporaryDirectory(prefix="fuzztla-")
        for library in self.libraries:
            Path(tmp.name, library.name).write_bytes(library.read_bytes())
        Path(tmp.name, name + ".tla").write_text(module)
        Path(tmp.name, name + ".cfg").write_text(cfg)
        return tmp

    @staticmethod
    def execute(command, cwd):
        with tempfile.TemporaryFile() as out:
            try:
                env = {k: v for k, v in os.environ.items() if k != "GH_TOKEN"}
                code = subprocess.run(command, cwd=cwd, env=env, stdout=out, stderr=out, timeout=60).returncode
            except subprocess.TimeoutExpired:
                code = 124
            out.seek(0)
            return code if code >= 0 else 128 - code, out.read(1 << 20).decode(errors="replace")

    def run(self, module, cfg):
        """(exit, output) of TLC and of Manyan."""
        name = re.search(r"MODULE\s+(\w+)", module).group(1)
        with self.directory(name, module, cfg) as d:
            tlc = self.execute(["java", "-Xmx1g", "-XX:+UseSerialGC", "-cp", self.tlc, "tlc2.TLC", "-workers", "1",
                                "-deadlock", "-cleanup", "-fp", "0", "-metadir", d + "/states",
                                "-config", name + ".cfg", name], d)
            manyan = self.execute([self.manyan, "-memory", "2G", "-workers", "1", "-deadlock",
                                   "-config", name + ".cfg", name + ".tla"], d)
        return tlc, manyan

    def spans(self, module):
        """SANY's syntax tree of module as (start, end, children) offsets into it."""
        name = re.search(r"MODULE\s+(\w+)", module).group(1)
        with self.directory(name, module, "") as d:
            code, out = self.execute(["java", "-cp", self.tlc, "tla2sany.xml.XMLExporter", "-o", "-t",
                                      name + ".tla"], d)
        try:
            root = ET.fromstring(out[out.index("<?xml"):])
        except (ValueError, ET.ParseError):
            return
        starts = [0]
        for line in module.splitlines(True):
            starts.append(starts[-1] + len(line))
        found = set()
        for node in root.iter():
            where = node.find("location")
            if where is None or where.findtext("filename") != name:
                continue
            at = lambda axis, end: int(where.find(axis).findtext(end))
            start = starts[at("line", "begin") - 1] + at("column", "begin") - 1
            end = starts[at("line", "end") - 1] + at("column", "end")
            if start < end and not module.startswith("----", start):
                found.add((start, end))
        tree = []
        for start, end in sorted(found, key=lambda s: (s[0], -s[1])):
            node = (start, end, [])
            while tree and not (tree[-1][0] <= start and end <= tree[-1][1]):
                tree.pop()
            if tree:
                tree[-1][2].append(node)
            tree.append(node)
            yield node


def classed(code):
    """Exit statuses that FuzzTLA counts as one: 75 and 76, 150 and 151."""
    return {76: 75, 151: 150}.get(code, code)


def message(output):
    """The first error, without its values and places."""
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    for i, line in enumerate(lines):
        if line.startswith(("Error:", "***", "Semantic error", "Lexical error")):
            if "unexpected exception" in line:
                # Java's message follows, on a line of its own.
                line += next((" " + l for l in lines[i + 1:] if l.startswith(": ")), "")
            elif line.endswith(":") and i + 1 < len(lines):
                line += " " + lines[i + 1]
            line = re.sub(r'"[^"]*"|<<.*>>|\{.*\}|\[.*\]|\d+', "_", line)
            return line[:200]
    return ""


# Documented differences, never filed. TLC's crashes are not copied (AGENTS.md;
# the manual's Limitations), and a run that hit a limit says nothing. The
# manual's other differences need SYMMETRY, VIEW or simulation, which FuzzTLA
# does not generate.
TLC_CRASHES = ("Java StackOverflowError", "java.lang.StackOverflowError", "java.lang.OutOfMemoryError",
               "java.lang.NullPointerException", "java.lang.ClassCastException", "java.lang.AssertionError",
               "Shouldn't call ")
LIMITS = ("-memory gave it", "ran out of memory", "past its limits")


def difference(tlc, manyan):
    """The signature of what differs, but its constructs, or None."""
    (t, tout), (m, mout) = tlc, manyan
    if 124 in (t, m) or t in (137, 143) or any(c in tout for c in TLC_CRASHES) or any(l in mout for l in LIMITS):
        return None
    if classed(t) != classed(m):
        kind = "crash" if m >= 128 and m != 255 or "bug in Manyan" in mout else "exit"
    else:
        states = [re.findall(r"(\d+) distinct states found, 0 states left", o) for o in (tout, mout)]
        if t or not all(states) or states[0][-1] == states[1][-1]:
            return None
        kind = "states"
    return {"kind": kind, "tlc": classed(t), "manyan": classed(m), "messages": [message(tout), message(mout)]}


def constructs(module, cfg):
    """The operators of TLA+ and its standard modules that module and cfg use."""
    module = re.sub(r"(?s)\(\*.*?\*\)|\\\*[^\n]*|^-{4,}.*?$|^={4,}|^EXTENDS[^\n]*", "", module, flags=re.M)
    defined = set(re.findall(r"(\w+)\s*(?:\([^()]*\))?\s*==", module))
    found = set(re.findall(r"\\[A-Za-z]+|\[\]|<>|~>|\|->|->|<=>|=>|~|[WS]F_|\]_|>>_|::|!|"
                           r"\b(?:ENABLED|UNCHANGED|CHOOSE|LET|LAMBDA|IF|CASE|OTHER|EXCEPT|SUBSET|UNION|DOMAIN|"
                           r"INSTANCE|RECURSIVE|TRUE|FALSE|Nat|Int|STRING|BOOLEAN)\b", module))
    found |= set(re.findall(r"\b([A-Z]\w+)\(", module)) - defined
    found |= set(re.findall(r"^\s*(INVARIANT|PROPERTY|CONSTRAINT|ACTION_CONSTRAINT|VIEW|SYMMETRY|CONSTANT)", cfg, re.M))
    return sorted(found)


def duplicate(a, b):
    """Two signatures that are taken to be one finding."""
    return all(a[k] == b[k] for k in ("kind", "tlc", "manyan", "messages")) and \
        (set(a["constructs"]) <= set(b["constructs"]) or set(b["constructs"]) <= set(a["constructs"]))


def reductions(checkers, module, cfg):
    """Smaller (module, cfg) pairs to try, the ones that remove most first."""
    lines = cfg.splitlines(True)
    for i, line in enumerate(lines):
        if re.match(r"\s*(INVARIANT|PROPERTY|CONSTRAINT|ACTION_CONSTRAINT|VIEW|SYMMETRY)", line):
            yield module, "".join(lines[:i] + lines[i + 1:])
    stripped = re.sub(r"(?s)[ \t]*\(\*.*?\*\)\n?", "", module)
    stripped = re.sub(r"\n\s*\n+", "\n", stripped)
    if stripped != module:
        yield stripped, cfg
    for name in re.findall(r"\b\w+\b", (re.search(r"^EXTENDS([^\n]*)", module, re.M) or [""] * 2)[1]):
        smaller = re.sub(r"(?m)^(EXTENDS.*?)(?:, *%s\b|\b%s *, *)" % (name, name), r"\1", module, count=1)
        if smaller != module:
            yield smaller, cfg
    nodes = list(checkers.spans(module))
    # Whole definitions and declarations that start a line.
    for start, end, _ in nodes:
        if start == 0 or module[start - 1] == "\n":
            yield module[:start] + module[end:].lstrip("\n"), cfg
    for start, end, children in sorted(nodes, key=lambda n: n[0] - n[1]):
        text = module[start:end]
        if "==" in text and len(children) < 2:
            continue
        # One element of a list or junction less.
        if len(children) > 1:
            for s, e, _ in children:
                before = re.search(r"(?:/\\|\\/|,)\s*$", module[start:s])
                after = re.match(r"\s*(?:/\\|\\/|,)\s*", module[e:end])
                if before:
                    yield module[:start + before.start()] + module[e:], cfg
                elif after:
                    yield module[:s] + module[e + after.end():], cfg
        for s, e, _ in children:
            part = module[s:e]
            if len(part) + 2 < len(text):
                yield module[:start] + ("(%s)" % part if re.search(r"\s", part) else part) + module[end:], cfg
        for smaller in ("TRUE", "FALSE", "1", "{}", "<<>>"):
            if len(smaller) < len(text):
                yield module[:start] + smaller + module[end:], cfg


def minimise(checkers, module, cfg, found, seconds):
    """module and cfg made smaller while they differ as found does."""
    deadline = time.monotonic() + seconds
    seen = set()
    smaller = True
    while smaller and time.monotonic() < deadline:
        smaller = False
        for candidate in reductions(checkers, module, cfg):
            if time.monotonic() > deadline:
                break
            if candidate in seen:
                continue
            seen.add(candidate)
            if difference(*checkers.run(*candidate)) == found:
                module, cfg = candidate
                smaller = True
                break
    return module, cfg


def signed(checkers, module, cfg, seconds):
    """A finding: the minimised module with what both checkers say of it, or None."""
    outputs = checkers.run(module, cfg)
    found = difference(*outputs)
    if not found:
        return None
    module, cfg = minimise(checkers, module, cfg, found, seconds)
    tlc, manyan = checkers.run(module, cfg)
    return {"module": module, "cfg": cfg, "tlc_output": tlc[1], "manyan_output": manyan[1],
            "exits": [tlc[0], manyan[0]], "signature": {**found, "constructs": constructs(module, cfg)}}


def attributed(fz, corpus):
    """Entries that FuzzTLA's triager lays on TLC, or on a documented difference or open finding."""
    # A failed triage attributes nothing; it prints why.
    subprocess.run([sys.executable, fz / "script/triager.py", corpus])
    known = set()
    for report in corpus.glob("*-triage.csv"):
        for line in report.read_text().splitlines()[1:]:
            entry, issue = line.split(",")[:2]
            documents = [*fz.glob("conformance/" + issue), *fz.glob("findings/TLC/" + issue),
                         *fz.glob("findings/SANY/" + issue)]
            documents += [f for f in fz.glob("findings/manyan/" + issue) if "state: open" in f.read_text()]
            if documents:
                known.add(entry)
    return known


def disagreeing(corpus):
    """Entries whose two checkers did not report alike. Until the aggregator
    takes an entry, each checker has its own copy, and it never takes one that
    crashed a checker."""
    import cbor2
    stages, paths = {}, {}
    for path in sorted(corpus.glob("0[234]*/*.cbor")):
        stages.setdefault(path.stem, {}).update(cbor2.loads(path.read_bytes()).get("stages", {}))
        paths[path.stem] = path
    for entry, path in paths.items():
        t, m = ((s.get("verdict"), classed(s.get("code")), (s.get("metrics") or {}).get("distinctStates")
                 if (s.get("metrics") or {}).get("phase") == "complete" else None)
                for s in (stages[entry].get(checker, {}) for checker in ("tlc", "generic")))
        if "crashed" in (t[0], m[0]) or t[0] and m[0] and t != m:
            yield path


def keep(out, checkers, corpus, entries, printed, known):
    """Write each disagreeing entry to out: its records, and where FuzzTLA can
    print it, its module, configurations and what both checkers say to each.
    Return (entry, module, cfg, difference) of those the triager leaves."""
    def one(entry):
        here = out / entry
        here.mkdir(parents=True)
        for record in corpus.glob("0[234]*/%s.*" % entry):
            (here / (record.parent.name + record.suffix)).write_bytes(record.read_bytes())
        found = []
        for cfg in sorted((printed / entry).glob("*.cfg")):
            module = (cfg.parent / "FuzzInput.tla").read_text()
            (here / "FuzzInput.tla").write_text(module)
            (here / cfg.name).write_text(cfg.read_text())
            ran = checkers.run(module, cfg.read_text())
            for checker, (code, output) in zip(("tlc", "manyan"), ran):
                (here / ("%s.%s.txt" % (cfg.stem, checker))).write_text("exit %d\n%s" % (code, output))
            if entry not in known:
                found.append((entry, module, cfg.read_text(), difference(*ran)))
        return found

    out.mkdir(parents=True, exist_ok=True)
    (out / "seeds.txt").write_text(seeds(corpus) + "\n")
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return [run for found in pool.map(one, entries) for run in found]


def find(a):
    fz, corpus = a.fuzztla.resolve(), a.corpus.resolve()
    checkers = Checkers(fz, a.manyan, a.tlc)
    known = attributed(fz, corpus)
    entries = {p.stem: p for p in disagreeing(corpus)}
    print("%d entries disagree, %d of them attributed by the triager" % (len(entries), len(known & entries.keys())))
    report = {"findings": [], "disagreeing": len(entries)}
    if entries:
        with tempfile.TemporaryDirectory() as printed:
            subprocess.run([fz / "bin/fuzztla", "print", "--corpus", corpus, "--output-dir", printed,
                            *entries.values()])
            runs = keep(a.entries_out.resolve(), checkers, corpus, entries, Path(printed), known)
        # The smallest module of each way to differ.
        groups = {}
        for entry, module, cfg, found in runs:
            if found:
                key = json.dumps(found)
                if key not in groups or len(module) < len(groups[key][1]):
                    groups[key] = (entry, module, cfg)
        chosen = list(groups.values())[:a.groups]
        print("%d reproduce, %d ways" % (sum(bool(r[3]) for r in runs), len(groups)))
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            findings = pool.map(lambda g: (g[0], signed(checkers, g[1], g[2], a.seconds)), chosen)
            report["findings"] = [{**f, "entry": entry[:8], "campaign": a.name, "seeds": seeds(corpus)}
                                  for entry, f in findings if f]
    a.out.write_text(json.dumps(report, indent=1))
    for f in report["findings"]:
        print(f["entry"], json.dumps(f["signature"]))


def blocks(body):
    """The module and configuration that an issue's text gives, if it does."""
    found = dict(re.findall(r"(?ms)^```(tla|cfg)\n(.*?)^```", body or ""))
    return (found["tla"], found["cfg"]) if len(found) == 2 and "MODULE" in found["tla"] else None


def title(finding):
    s = finding["signature"]
    what = "completes with other states than TLC" if s["kind"] == "states" else \
        "exits %d where TLC exits %d" % (finding["exits"][1], finding["exits"][0])
    return "FuzzTLA: Manyan %s (%s)" % (what, " ".join(s["constructs"][:8]) or "no operators")


def body(finding, versions, run):
    noise = re.compile(r"TLC2 Version|Warning: Please run|\(Use the -nowarning|Running |Parsing file|Semantic processing|Linting of")
    cut = lambda out: "\n".join([l for l in out.strip().splitlines() if not noise.match(l)][:60])
    marker = "<!-- fuzztla %s -->\n" % json.dumps(finding["signature"]).replace(">", "\\u003e")
    return marker + """Manyan and TLC disagree on this module. FuzzTLA generated it and `tests/fuzztla.py` minimised it.

```tla
%s
```

```cfg
%s
```

TLC (`java -cp tla2tools.jar tlc2.TLC -workers 1 -deadlock -fp 0 -config M.cfg M`) exits %d:

```text
%s
```

Manyan (`manyan -memory 2G -workers 1 -deadlock -config M.cfg M.tla`) exits %d:

```text
%s
```

- %s
- Campaign %s, entry `%s`, seeds: %s
- Run: %s
""" % (finding["module"].strip(), finding["cfg"].strip(), finding["exits"][0], cut(finding["tlc_output"]),
        finding["exits"][1], cut(finding["manyan_output"]), versions, finding["campaign"], finding["entry"],
        finding["seeds"], run)


def known_issues(repo):
    """(where, signature or None, module and configuration or None) of the open
    issues and those closed as not planned. Only issues with a label: setting
    one takes write access, and what is here gets run."""
    out = subprocess.run(["gh", "issue", "list", "-R", repo, "--state", "all", "--limit", "1000",
                          "--json", "number,body,state,stateReason,labels"],
                         check=True, capture_output=True, text=True).stdout
    for issue in json.loads(out):
        if issue["labels"] and (issue["state"] == "OPEN" or issue["stateReason"] == "NOT_PLANNED"):
            marker = re.search(r"<!-- fuzztla (\{.*\}) -->", issue["body"])
            yield "#%d" % issue["number"], marker and json.loads(marker.group(1)), blocks(issue["body"])


def known_findings(fz):
    """The same of FuzzTLA's open findings."""
    for test in sorted(fz.glob("regression-tests/manyan/*")):
        finding = fz / "findings/manyan" / (test.name.rsplit("-", 1)[0] + ".md")
        if finding.is_file() and "state: open" in finding.read_text():
            text = (test / "test.yaml").read_text()
            module = re.search(r"^module: (\S+)", text, re.M).group(1)
            config = re.search(r"^config: (\S+)", text, re.M).group(1)
            yield test.name, None, ((test / (module + ".tla")).read_text(), (test / config).read_text())


def next_milestone(repo):
    """The open milestone of the lowest version: the next release's."""
    out = subprocess.run(["gh", "api", "repos/%s/milestones?state=open" % repo, "-q", ".[].title"],
                         check=True, capture_output=True, text=True).stdout.split()
    versions = [t for t in out if re.fullmatch(r"\d+(\.\d+)*", t)]
    return min(versions, key=lambda t: tuple(map(int, t.split("."))), default=None)


def file(a):
    fz = a.fuzztla.resolve()
    checkers = Checkers(fz, a.manyan, a.tlc)
    findings = [f for report in a.reports for f in json.loads(report.read_text())["findings"]]
    findings.sort(key=lambda f: len(f["module"]))
    print("%d findings from %d campaigns" % (len(findings), len(a.reports)))
    if not findings:
        return
    issues = [*known_issues(a.repo), *known_findings(fz)]
    known = [(where, signature) for where, signature, _ in issues if signature]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        run = pool.map(lambda k: (k[0], signed(checkers, *k[2], a.seconds)),
                       [k for k in issues if not k[1] and k[2]])
        known += [(where, f["signature"]) for where, f in run if f]
    print("known:", ", ".join(where for where, _ in known) or "none")
    milestone = next_milestone(a.repo)
    print("labels %s, milestone %s" % (", ".join(LABELS), milestone or "none"))
    created = 0
    for f in findings:
        same = next((where for where, s in known if duplicate(f["signature"], s)), None)
        if same:
            print("== %s: %s is as %s" % (f["campaign"], f["entry"], same))
            continue
        known.append(("%s above" % f["entry"], f["signature"]))
        if created == a.cap:
            print("== over the cap of %d, not filed: %s" % (a.cap, title(f)))
            continue
        created += 1
        text = body(f, a.versions, a.run)
        print("== %s\n%s" % (title(f), text))
        if a.create:
            subprocess.run(["gh", "issue", "create", "-R", a.repo, *(x for l in LABELS for x in ("--label", l)),
                            *(("--milestone", milestone) if milestone else ()), "--title", title(f),
                            "--body-file", "-"], input=text, text=True, check=True)
    print("%d %s" % (created, "filed" if a.create else "would be filed (dry run)"))


def regress(a):
    fz = a.fuzztla.resolve()
    sys.path.insert(0, str(fz / "script"))
    import regression
    checker = regression.all_checkers()["manyan"]
    checker = regression.replace(checker, executable=a.manyan.resolve(), version_file=None)
    tests = regression.discover(["manyan-*"])
    assert tests, "no tests of Manyan's findings"

    def passes(test):
        code = regression.run(checker, test, 120, 0)
        reference = test.recorded("tlc")["exit"]
        return code, reference, checker.outcome(code) == checker.outcome(reference)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(zip(tests, pool.map(passes, tests)))
    failed = 0
    for test, (code, reference, ok) in results:
        if not ok and test.name not in STILL_OPEN:
            failed += 1
            print("%s: exit %d, TLC %d" % (test.name, code, reference))
        elif ok and test.name in STILL_OPEN:
            print("%s passes: take it out of STILL_OPEN" % test.name)
    print("%d tests of Manyan's findings, %d fail, %d known to fail" % (len(tests), failed, len(STILL_OPEN)))
    sys.exit(bool(failed))


def pinned_jar():
    """make tla-tools' jar of the Makefile's TLC commit."""
    rev = re.search(r"^TLA_REV = (\w+)", (Path(__file__).parent.parent / "Makefile").read_text(), re.M)[1]
    return Path(".obj/tla") / rev / "tla2tools.jar"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(required=True)
    for function in (campaign, find, file, prune, regress):
        p = commands.add_parser(function.__name__)
        p.set_defaults(function=function)
        p.add_argument("--fuzztla", type=Path, default=Path("fuzztla"))
        p.add_argument("--manyan", type=Path, default=Path("manyan"))
        p.add_argument("--tlc", type=Path, default=pinned_jar())
        if function is campaign:
            p.add_argument("how", choices=["pbt", "gbt", "mt", "mt-temporal"])
            p.add_argument("corpus", type=Path)
            p.add_argument("--minutes", type=float, default=60)
            p.add_argument("--base", type=Path)
        if function is prune:
            p.add_argument("corpus", type=Path)
        if function is find:
            p.add_argument("corpus", type=Path)
            p.add_argument("--out", type=Path, required=True)
            p.add_argument("--name", default="pbt", help="the campaign, for the issue")
            p.add_argument("--entries-out", type=Path, required=True, help="where each disagreeing entry goes")
            p.add_argument("--groups", type=int, default=16, help="ways to differ to minimise")
        if function in (find, file):
            p.add_argument("--seconds", type=int, default=600, help="to minimise one module")
        if function is file:
            p.add_argument("reports", type=Path, nargs="*")
            p.add_argument("--create", action="store_true")
            p.add_argument("--cap", type=int, default=5)
            p.add_argument("--repo", default="soasme/manyan")
            p.add_argument("--versions", default="local build")
            p.add_argument("--run", default="local")
    a = parser.parse_args()
    a.function(a)


if __name__ == "__main__":
    main()
