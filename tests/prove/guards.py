"""Writes the guards of a NAME.check.lean from the premises of NAME.lean's
theorems of the specification: between `-- premises` and `-- end premises`,
one `#guard` per premise `h_*`, its two sides as the theorem has them, the
theorem's variables given the values of the `-- world VAR = VALUE` lines
there. Prints the check file so written; check.sh diffs it against the file.

Usage: python3 -I tests/prove/guards.py NAME.lean NAME.check.lean
"""
import re
import sys


def premises(lean):
    found, on = {}, False
    for line in open(lean):
        if line.startswith("theorem "):   # a `_spec` of no `∃ f` ends at the next theorem
            on = bool(re.match(r"theorem \w+_(spec|toLtl) ", line))
        h = re.match(r"    \((h_\w+) : (.*)\)(?: :)?$", line.rstrip("\n"))
        if on and h:
            found[h[1], h[2]] = None
        if "∃ f" in line:
            on = False
    return list(found)


def guard(name, premise, world):
    premise = premise.replace("n states enabled", "12 none none").replace(") n).ev", ") 12).ev")
    for var, value in world.items():
        premise = re.sub(rf"\b{var}\b", lambda _: value, premise)
    left, right = premise.rsplit(" = ", 1)
    if right == "true":
        return f"#guard /- {name} -/ {left}\n"
    if not right.startswith(".ok (.set "):
        sys.exit(f"guards.py: {name}: a premise of another form: {right}")
    return f"#guard /- {name} -/ Premise.gives ({left})\n  {right[len('.ok (.set '):-1]}\n"


def main(lean, check):
    text = open(check).read()
    block = re.search(r"^-- premises\n(.*?)^-- end premises\n", text, re.M | re.S)
    # one marker without its other would leave the file as it is
    marks = re.findall(r"^-- (end )?premises$", text, re.M)
    if marks != (["", "end "] if block else []):
        sys.exit(f"guards.py: {check}: `-- premises` and `-- end premises` not paired")
    if block:
        lines = re.findall(r"^-- world (\w+) = (.*)\n", block[1], re.M)
        out = "".join(f"-- world {v} = {x}\n" for v, x in lines)
        out += "".join(guard(n, p, dict(lines)) for n, p in premises(lean))
        text = text[: block.start(1)] + out + text[block.end(1):]
    sys.stdout.write(text)


main(*sys.argv[1:])
