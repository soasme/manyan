"""-run-dir writes each counterexample as ITF (docs/manual.md: Counterexamples in ITF),
from every engine of the explicit search, as the schema says, with the same states.

usage: itf.py MANYAN

A counter, a branching model, a deadlock, a lasso and a model of every kind of value
are each checked in the search, with -workers, -jit and -comp: the files written, each
valid ITF (tests/itf_check.py), the same states from every engine, a lasso's loop, the
constants as params, each value as the schema has it. -symbolic writes its own, with
its types; a check that finds nothing writes nothing.
"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path
import itf_check
import tmpdirs  # noqa: E402,F401  (#1744)

ENGINES = [[], ["-workers", "2"], ["-jit"], ["-comp"], ["-workers", "2", "-jit"]]

MODELS = {
    "Counter": ("VARIABLE\n  \\* @type: Int;\n  n\nInit == n = 0\nNext == n' = n + 1\nInv == n < 5\n", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    # 0 -> 1 or 2 -> 3 -> 4 -> 5 -> 0: the violation at 5 is 4 steps away, by two paths
    "Diamond": ("VARIABLE s\nInit == s = 0\nNext == \\/ s = 0 /\\ s' \\in {1, 2}\n        \\/ s \\in {1, 2} /\\ s' = 3\n"
                "        \\/ s = 3 /\\ s' = 4\n        \\/ s = 4 /\\ s' = 5\n        \\/ s = 5 /\\ s' = 0\nInv == s # 5\n", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    # stops at 3: a deadlock 3 steps from the initial state
    "Stops": ("VARIABLE n\nInit == n = 0\nNext == n < 3 /\\ n' = n + 1\n", "INIT Init\nNEXT Next\n"),
    "Lasso": ("VARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nNever == <>(x = 5)\n",
              "SPECIFICATION Spec\nPROPERTY Never\n"),
    "Rich": ("CONSTANT Procs\nVARIABLES n, s, q, r, f, t, b, m\n"
             "Init == /\\ n = 0 /\\ s = {} /\\ q = <<>> /\\ r = [a |-> 0, b |-> \"x y\"] /\\ f = [p \\in Procs |-> 0]\n"
             "        /\\ t = <<1, \"a\">> /\\ b = FALSE /\\ m = [i \\in {1, 3} |-> {i}]\n"
             "Next == /\\ n' = n + 1 /\\ s' = s \\cup {n} /\\ q' = Append(q, n) /\\ r' = [r EXCEPT !.a = n]\n"
             "        /\\ f' = [f EXCEPT ![CHOOSE p \\in Procs : TRUE] = n] /\\ t' = <<n, \"a\">> /\\ b' = ~b\n"
             "        /\\ m' = [i \\in {1, 3} |-> {n + i}]\nInv == n < 3\n", "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Procs = {p1, p2}\n"),
}


def check(cond, what):
    if not cond:
        sys.exit(f"itf.py: FAILED: {what}")


def run(manyan, directory, model, *args):
    p = subprocess.run([manyan, *args, "-config", f"{model}.cfg", model], cwd=directory, capture_output=True, text=True, timeout=300)
    return p.returncode, p.stdout, p.stderr


def ok(f):
    try:
        f()
    except AssertionError:
        return False
    return True


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for name, (body, cfg) in MODELS.items():
            (d / f"{name}.tla").write_text(f"---- MODULE {name} ----\nEXTENDS Naturals, Sequences, TLC\n{body}====\n")
            (d / f"{name}.cfg").write_text(cfg)
        # the ITF of each counterexample, whichever engine found it
        check(not ok(lambda: itf_check.validate({"vars": ["n"], "states": [{"n": 5}]})), "a JSON number is not ITF")
        check(not ok(lambda: itf_check.validate({"vars": ["n"], "states": [{}]})), "a state without its variable is not ITF")
        check(not ok(lambda: itf_check.validate({"vars": ["n"], "states": [{"n": True}], "loop": 1})), "a loop past the states is not ITF")
        for model, args, want in (("Counter", [], 6), ("Rich", [], 4), ("Diamond", [], 5), ("Lasso", [], 3), ("Stops", [], 4)):
            seen = []
            for engine in ENGINES:
                out_dir = d / f"run-{model}-{len(seen)}"
                code, out, err = run(manyan, d, model, *engine, *args, "-run-dir", str(out_dir))
                check(code in (11, 12, 13) and not err.strip().startswith("Cannot write"), f"{model} {engine}: exit {code}:\n{out}{err}")
                files = sorted(p.name for p in out_dir.iterdir())
                index = "violation0.itf.json" if code == 11 else "violation1.itf.json"
                check(files == sorted([index, "violation.itf.json"]), f"{model} {engine}: wrote {files}, not {index} and violation.itf.json")
                doc = itf_check.validate(json.loads((out_dir / "violation.itf.json").read_text()))
                check(doc == json.loads((out_dir / index).read_text()), f"{model}: the two files differ")
                check(len(doc["states"]) == want, f"{model} {engine}: {len(doc['states'])} states, not {want}")
                check([s["#meta"]["index"] for s in doc["states"]] == list(range(want)), f"{model}: states are numbered from 0")
                if model == "Lasso":
                    check(doc["loop"] == 0, f"Lasso: the lasso goes back to state 0: {doc.get('loop')}")
                elif model == "Rich":
                    check(doc["params"] == ["Procs"] and doc["states"][0]["Procs"] == {"#set": ["p1", "p2"]}, f"Rich: the constants are in the states: {doc['params']}")
                seen.append(itf_check.states(doc))
            check(all(s == seen[0] for s in seen), f"{model}: the engines' states differ")
        # the values, as the schema has them
        doc = json.loads((d / "run-Rich-0" / "violation.itf.json").read_text())
        last = doc["states"][3]
        check(last["n"] == {"#bigint": "3"} and last["b"] is True and last["q"] == [{"#bigint": str(i)} for i in range(3)], f"Rich: values: {last}")
        check(last["s"] == {"#set": [{"#bigint": str(i)} for i in range(3)]} and last["r"] == {"a": {"#bigint": "2"}, "b": "x y"}, f"Rich: set, record: {last}")
        check(last["m"] == {"#map": [[{"#bigint": "1"}, {"#set": [{"#bigint": "3"}]}], [{"#bigint": "3"}, {"#set": [{"#bigint": "5"}]}]]}, f"Rich: map: {last['m']}")
        check(last["f"] == {"#map": [["p1", {"#bigint": "2"}], ["p2", {"#bigint": "0"}]]}, f"Rich: a function of model values: {last['f']}")
        check(last["t"] == [{"#bigint": "2"}, "a"], f"Rich: a tuple: {last['t']}")
        # -symbolic writes what it wrote
        out_dir = d / "run-symbolic"
        code, _, _ = run(manyan, d, "Counter", "-symbolic", "-length", "10", "-run-dir", str(out_dir))
        doc = itf_check.validate(json.loads((out_dir / "violation.itf.json").read_text()))
        check(code == 12 and len(doc["states"]) == 6 and "varTypes" in doc["#meta"], f"-symbolic -run-dir: {code}, {doc['#meta']}")
        # a check that finds nothing writes nothing
        out_dir = d / "run-none"
        code, _, _ = run(manyan, d, "Stops", "-deadlock", "-run-dir", str(out_dir))
        check(code == 0 and not out_dir.exists(), "a pass writes no file")
    print("itf.py: passed")


if __name__ == "__main__":
    main()
