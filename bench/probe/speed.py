"""Each listed module under base/ and head/, back to back on one machine."""
import json, os, sys, tempfile

sys.path.insert(0, os.path.abspath("bench/tlapsbench"))
import tlapsbench as T

shard, corpus, lib = int(sys.argv[1]), sys.argv[2], sys.argv[3]
mods = [l.strip() for l in open("bench/tlapsbench/modules.txt") if l.strip()][shard::18]
CAP = T.COMPILE_CAP
root, rows = os.getcwd(), []
os.makedirs("out", exist_ok=True)
for i, rel in enumerate(mods):
    T.COMPILE_CAP = 5400 if rel in T.TIMING_LIMITED else CAP  # to get its numbers at all
    for side in (("base", "head") if i % 2 == 0 else ("head", "base")):
        os.chdir(os.path.join(root, side))
        os.environ["LEAN_PATH"] = os.path.abspath(".lake/build/lib/lean")
        with tempfile.TemporaryDirectory() as tmp:
            row = T.module(rel, corpus, lib, tmp) | {"side": side, "first": i % 2 == (side == "head")}
        os.chdir(root)
        rows.append(row)
        print(json.dumps({k: row.get(k) for k in ("name", "side", "compile", "compile_s", "proved", "open_steps")}), flush=True)
        with open("out/speed-%d.json" % shard, "w") as f:
            json.dump(rows, f)
