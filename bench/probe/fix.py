"""One module under each side's checkout, back to back on one machine."""
import json, os, sys, tempfile

sys.path.insert(0, os.path.abspath("bench/tlapsbench"))
import tlapsbench as T

name, sides, rel, corpus, lib = sys.argv[1:]
T.COMPILE_CAP = 5400 if rel in T.TIMING_LIMITED else T.COMPILE_CAP
root, rows = os.getcwd(), []
os.makedirs("out", exist_ok=True)
for side in sides.split():
    os.chdir(os.path.join(root, side))
    os.environ["LEAN_PATH"] = os.path.abspath(".lake/build/lib/lean")
    with tempfile.TemporaryDirectory() as tmp:
        row = T.module(rel, corpus, lib, tmp) | {"side": side}
    os.chdir(root)
    rows.append(row)
    print(json.dumps({k: row.get(k) for k in ("name", "side", "compile", "compile_s", "generated", "proved", "open_steps")}), flush=True)
    with open("out/fix-%s.json" % name, "w") as f:
        json.dump(rows, f)
