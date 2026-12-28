"""Run `manyan-sem prove` at each commit of the checkout c/ and count its theorems."""
import json, os, re, subprocess, sys

shas, corpus, lib = sys.argv[1].split(), sys.argv[2], sys.argv[3]
MODS = {"InternalMemory": "tlaplus_examples_SpecifyingSystems_Composing/InternalMemory_proof.tla",
        "Bakery": "tlaplus_examples_Bakery-Boulangerie/Bakery.tla"}
os.makedirs("out", exist_ok=True)
rows = []
for s in shas:
    n, sha = s.split(":")
    subprocess.run(["git", "-C", "c", "checkout", "-q", "-f", sha], check=True)
    built = subprocess.run(["lake", "build", "manyan-sem"], cwd="c", capture_output=True, text=True)
    row = {"n": int(n), "sha": sha, "built": built.returncode == 0}
    if built.returncode:
        row["log"] = built.stdout[-2000:]
    else:
        for name, rel in MODS.items():
            p = subprocess.run([os.path.abspath("c/.lake/build/bin/manyan-sem"), "-DTLA-Library=" + lib, "prove",
                                os.path.join(corpus, "source", rel)], capture_output=True, text=True, timeout=600)
            with open("out/%s-%s.lean" % (n, name), "w") as f:
                f.write(p.stdout)
            row[name] = [p.returncode, len(re.findall(r"^theorem ", p.stdout, re.M)), len(p.stdout.encode())]
    rows.append(row)
    print(json.dumps({k: v for k, v in row.items() if k != "log"}), flush=True)
    with open("out/gen-%s.json" % rows[0]["n"], "w") as f:
        json.dump(rows, f)
