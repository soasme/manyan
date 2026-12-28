"""Each listed module under base/ and head/, back to back on one machine."""
import json, os, sys, tempfile

sys.path.insert(0, os.path.abspath("bench/tlapsbench"))
import tlapsbench as T

shard, a, b, mod, corpus, lib = sys.argv[1:]
mods = [mod]
CAP = T.COMPILE_CAP
root, rows = os.getcwd(), []
os.makedirs("out", exist_ok=True)
for i, rel in enumerate(mods):
    T.COMPILE_CAP = 5400 if rel in T.TIMING_LIMITED else CAP  # to get its numbers at all
    for side in (a, b):
        os.chdir(os.path.join(root, side))
        os.environ["LEAN_PATH"] = os.path.abspath(".lake/build/lib/lean")
        with tempfile.TemporaryDirectory() as tmp:
            row = T.module(rel, corpus, lib, tmp) | {"side": side, "first": side == a}
        os.chdir(root)
        rows.append(row)
        print(json.dumps({k: row.get(k) for k in ("name", "side", "compile", "compile_s", "proved", "open_steps")}), flush=True)
        with open("out/speed-%s.json" % shard, "w") as f:
            json.dump(rows, f)
