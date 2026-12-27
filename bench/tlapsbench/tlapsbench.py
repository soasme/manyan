#!/usr/bin/env python3
"""TLAPS-Bench under `manyan-sem prove`, one JSON row per module.

  tlapsbench.py run     --corpus DIR --lib D1:D2 --shard I --shards N --out DIR
  tlapsbench.py merge   OUT.json OUT.md ROW.json...    (rows of every shard)
  tlapsbench.py compare BASE.json HEAD.json            (exit 1 if a theorem is lost)

A module is read (Static.lean: steps, unread steps), written as Lean
(`manyan-sem prove`) and compiled; a theorem is proved whole when its
`<Thm>_holds` rests on no axiom beyond TRUSTED, as `tests/prove/check.sh`
has it.  A missing `sorryAx` proves nothing: Lean keeps a declaration the
kernel rejects (one naming a theorem that timed out) as an axiom.

A compile is classified by how lean's process ended: "timeout" (the cap),
"killed" (a signal or out of memory), "errors" (any other failure) or "ok"
(exit 0, with every theorem's axioms printed).  Open steps are unknown (null)
for a module with no file, or whose compile did not end.
Run from the repository root with
`lean` on PATH and LEAN_PATH naming the built Manyanlib.
"""
import json, os, re, subprocess, sys, tempfile, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
STATIC_CAP, GEN_CAP, COMPILE_CAP = 900, 120, 1800
STATIC_MB, COMPILE_MB = 2500, 12000
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
# compiles right at COMPILE_CAP, so whether it finishes is the runner's luck: it is
# run and listed, and its theorems are totalled apart and never gained or lost
TIMING_LIMITED = {"AtomicBakery/AtomicBakeryWithoutSMT.tla"}
COLS = ["kw", "theorems", "steps", "unread", "generated", "tla_calls", "bare_sorry", "comments"]


def sh(cmd, cap, out):
    """Run cmd to the file `out`: (exit code or 'timeout', seconds, peak MB)."""
    t = time.time()
    with open(out, "w") as f:
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        late = threading.Timer(cap, lambda: os.killpg(p.pid, 9))
        late.start()
        _, status, ru = os.wait4(p.pid, 0)
        timed_out = not late.is_alive()
        late.cancel()
    code = "timeout" if timed_out else os.waitstatus_to_exitcode(status)
    return code, round(time.time() - t, 1), round(ru.ru_maxrss / 1024)


def read(path):
    with open(path, errors="replace") as f:
        return f.read()


def counted(log):
    """The theorems of a compile's `#print axioms` lines that are proved."""
    axioms = dict(re.findall(r"'(?:\S+\.)?(\S+)_holds' depends on axioms: \[(.*)\]", log))
    return sorted(n for n, a in axioms.items() if set(a.split(", ")) <= TRUSTED)


def owned(decl, names, own):
    """Whether `decl`, a theorem or a step of one, is of the module's own theorems, not an extended one's."""
    of = max((n for n in names if decl.startswith(n + "_")), key=len, default=None)
    return of is None or of in own


def compiled(code, log, names, text="", own=None):
    """A row's compile fields, from lean's exit, its log and the theorems asked about."""
    printed = all(re.search(r"[.']%s_holds' (depends|does not depend) on" % re.escape(n), log) for n in names)
    if code == "timeout":
        status = "timeout"
    elif code < 0 or code >= 128 or "INTERNAL PANIC: out of memory" in log:
        status = "killed"
    else:
        status = "ok" if code == 0 and printed else "errors"
    ended = status in ("ok", "errors")
    errors = len(re.findall(r"^\S+:\d+:\d+: error", log, re.M))
    at = [int(n) for n in re.findall(r"^\S+:(\d+):\d+: warning: declaration uses ['`]sorry", log, re.M)]
    lines = text.splitlines()
    decl = lambda n: next((m[1] for l in reversed(lines[:n]) if (m := re.match(r"theorem (\S+)", l))), "")
    opened = sum(own is None or owned(decl(n), names, own) for n in at)
    return {"proved": [n for n in counted(log) if own is None or n in own], "open_steps": opened if ended else None, "errors": errors, "compile": status}


def module(rel, corpus, lib, tmp):
    row = {"name": rel}
    src = os.path.join(corpus, "source", rel)
    # what the module has, read by lean's interpreter
    lst = os.path.join(tmp, "one.list")
    with open(lst, "w") as f:
        f.write(src + "\n")
    code, row["static_s"], _ = sh(["lean", "-M", str(STATIC_MB), "--run", os.path.join(HERE, "Static.lean"),
                        lst, os.path.join(corpus, "source") + "/"] + lib.split(":"), STATIC_CAP, os.path.join(tmp, "static"))
    tsv = [l.split("\t") for l in read(os.path.join(tmp, "static")).splitlines() if l.startswith(rel + "\t")]
    if code != 0 or not tsv:
        return row | {"static": "timeout" if code == "timeout" else "FAIL", "reason": f"static exit {code}"}
    r = tsv[0]
    row["static"] = r[1]
    # a module SANY itself refuses (two prefix and infix operators of overlapping precedence, which
    # tlapm reads): not one `manyan-sem` should load
    if r[1] == "LOAD-ERR" and "precedence ranges overlap" in (r[3] if len(r) > 3 else ""):
        row["static"] = "invalid-tla"
    if r[1] != "OK":
        return row | {"reason": r[3] if len(r) > 3 else ""}
    row |= dict(zip(COLS, map(int, r[2:10])))
    row["kinds"] = r[10] if len(r) > 10 else ""
    own = set(r[11].split(",")) if len(r) > 11 else set()
    # the Lean file of its goals
    gen = os.path.join(tmp, "m.lean")
    code, row["gen_s"], _ = sh([".lake/build/bin/manyan-sem", "-DTLA-Library=" + lib, "prove", src], GEN_CAP, gen)
    if code != 0:
        return row | {"compile": "no-file", "open_steps": None, "reason": f"prove exit {code}: " + read(gen)[:300]}
    text = read(gen)
    row["lean_bytes"] = len(text.encode())
    ns = re.search(r"^namespace (\S+)", text, re.M)  # the file's names are in it
    names = re.findall(r"^theorem (\S+)_holds\b", text, re.M)
    with open(gen, "a") as f:
        f.writelines(f"#print axioms {ns.group(1) + '.' if ns else ''}{n}_holds\n" for n in names)
    code, row["compile_s"], row["compile_mb"] = sh(["lean", "-M", str(COMPILE_MB), gen], COMPILE_CAP, os.path.join(tmp, "compile"))
    log = read(os.path.join(tmp, "compile"))
    lines = text.splitlines()
    at = [int(n) for n in re.findall(r"^\S+:(\d+):\d+: warning: declaration uses ['`]sorry", log, re.M)]
    print("OPEN", len(at), [next((l.split()[1] for l in reversed(lines[:n]) if l.startswith("theorem ")), "?") for n in at], flush=True)
    print("HOLDS", names, flush=True)
    row["theorem_names"] = [n for n in names if n in own]
    row |= compiled(code, log, names, text, own)
    if row["compile"] != "ok":
        row["reason"] = next((l for l in log.splitlines() if "error" in l), "exit %s" % code)[:300]
    return row


def run(a):
    mods = [l.strip() for l in open(os.path.join(HERE, "modules.txt")) if l.strip()]
    os.makedirs(a["out"], exist_ok=True)
    rows = []
    for i, rel in enumerate(mods):
        if i % int(a["shards"]) != int(a["shard"]):
            continue
        with tempfile.TemporaryDirectory() as tmp:
            rows.append(module(rel, a["corpus"], a["lib"], tmp))
        print(json.dumps(rows[-1])[:300], flush=True)
        with open(os.path.join(a["out"], "shard-%s.json" % a["shard"]), "w") as f:
            json.dump(rows, f)


def totals(rows):
    limited = [r for r in rows if r["name"] in TIMING_LIMITED]
    steady = [r for r in rows if r["name"] not in TIMING_LIMITED]
    ok = [r for r in steady if r.get("static") == "OK"]
    s = lambda k: sum(r.get(k) or 0 for r in ok)
    generated = sum(r.get("compile") != "no-file" for r in ok + [r for r in limited if r.get("static") == "OK"])
    invalid = sum(r.get("static") == "invalid-tla" for r in rows)
    return {"modules": len(rows), "generated": generated, "theorems": s("theorems"), "steps": s("steps"),
            "unread": s("unread"), "proved_whole": sum(len(r.get("proved", [])) for r in steady),
            "timing_limited_proved": sum(len(r.get("proved", [])) for r in limited),
            "open_steps": s("open_steps"), "open_unknown": sum(r.get("open_steps", 0) is None for r in rows),
            "compile_killed": sum(r.get("compile") == "killed" for r in rows), "compile_timeout": sum(r.get("compile") == "timeout" for r in rows),
            "compile_errors": sum(r.get("compile") == "errors" for r in rows),
            "invalid_tla": invalid, "not_generated": len(rows) - generated - invalid}


def merge(out_json, out_md, files):
    rows = sorted((r for f in files for r in json.load(open(f))), key=lambda r: r["name"])
    t = totals(rows)
    with open(out_json, "w") as f:
        json.dump({"commit": os.environ.get("GITHUB_SHA", ""), "totals": t, "modules": rows}, f, indent=1)
    md = ["## TLAPS-Bench: manyan-sem prove", "", " · ".join(f"**{k}** {v}" for k, v in t.items()), "",
          "| module | static | thms | whole | steps | unread | open | compile | s | MB | file MB | reason |", "|---|---|--:|--:|--:|--:|--:|---|--:|--:|--:|---|"]
    for r in rows:
        md.append("| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |".format(
            r["name"], r.get("static"), r.get("theorems", ""), len(r.get("proved", [])) if "proved" in r else "",
            r.get("steps", ""), r.get("unread", ""), "?" if r.get("open_steps", "") is None else r.get("open_steps", ""), r.get("compile", ""),
            r.get("compile_s", ""), r.get("compile_mb", ""), round(r["lean_bytes"] / 1e6, 1) if "lean_bytes" in r else "", (r.get("reason", "") or "").replace("|", "/").replace("\n", " ")[:120]))
    open(out_md, "w").write("\n".join(md) + "\n")


def proved(path):
    d = json.load(open(path))
    return d["totals"], {f"{r['name']}:{n}" for r in d["modules"] if r["name"] not in TIMING_LIMITED for n in r.get("proved", [])}


def compare(base, head):
    (bt, b), (ht, h) = proved(base), proved(head)
    gained, lost = sorted(h - b), sorted(b - h)
    print("## Against the base\n")
    print("| | base | head |\n|---|--:|--:|")
    built = lambda p: sum(r.get("compile") == "ok" for r in json.load(open(p))["modules"])
    print(f"| modules that build | {built(base)} | {built(head)} |")
    for k in ht:
        print(f"| {k} | {bt.get(k, '')} | {ht[k]} |")
    print(f"\n**Gained {len(gained)}**, **lost {len(lost)}**\n")
    for title, xs in (("Gained", gained), ("Lost", lost)):
        if xs:
            print(f"<details><summary>{title} ({len(xs)})</summary>\n\n" + "\n".join(f"- {x}" for x in xs) + "\n\n</details>\n")
    bm = {r["name"]: r for r in json.load(open(base))["modules"]}
    print("Timing-limited modules, outside the totals above:\n\n| module | run | compile | proved | open | s |\n|---|---|---|--:|--:|--:|")
    for r in json.load(open(head))["modules"]:
        if r["name"] in TIMING_LIMITED:
            for run, m in (("base", bm.get(r["name"], {})), ("head", r)):
                n = len(m["proved"]) if "proved" in m else ""
                print(f"| {r['name']} | {run} | {m.get('compile', '')} | {n} | {'?' if m.get('open_steps', '') is None else m.get('open_steps', '')} | {m.get('compile_s', '')} |")
    print()
    rows = ["| module | MB base | MB head | s base | s head |", "|---|--:|--:|--:|--:|"]
    for r in json.load(open(head))["modules"]:
        o = bm.get(r["name"], {})
        # every module that compiled, so Paxos/Voting's peak is always there; others only when 20% apart
        if "compile_mb" in r and (r["name"].startswith("Paxos/Voting") or abs(r["compile_mb"] - o.get("compile_mb", 0)) > 0.2 * max(o.get("compile_mb", 0), 500)):
            rows.append(f"| {r['name']} | {o.get('compile_mb', '')} | {r['compile_mb']} | {o.get('compile_s', '')} | {r['compile_s']} |")
    print("Compile peak memory and time (Paxos/Voting always; others when memory moved by over 20%):\n\n" + "\n".join(rows) + "\n")
    return 1 if lost else 0


if __name__ == "__main__":
    c, args = sys.argv[1], sys.argv[2:]
    if c == "run":
        run({k[2:]: v for k, v in zip(args[::2], args[1::2])})
    elif c == "merge":
        merge(args[0], args[1], args[2:])
    elif c == "compare":
        sys.exit(compare(*args))
