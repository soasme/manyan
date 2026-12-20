"""Each definition lean/Manyanlib/Ref/Modules.lean proves a built-in against is the
standard module's own: the text of each `#guard reads "..."` there is in
the module as the TLC jar has it, whitespace aside. The jar's Naturals is
a stub; tests/SpecifyingSystems/Naturals.tla is the book's, as
tlaplus/Examples has it (specifications/SpecifyingSystems/Standard).

    python3 tests/ref_modules.py JAR
"""
import pathlib
import re
import sys
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent


def squash(s):
    return " ".join(s.split())


jar = zipfile.ZipFile(sys.argv[1])
modules = squash(" ".join(jar.read(n).decode() for n in jar.namelist()
                          if re.fullmatch(r"tla2sany/StandardModules/[A-Za-z]+\.tla", n))
                  + " " + " ".join(p.read_text() for p in (ROOT / "tests/SpecifyingSystems").glob("*.tla")))
lean = (ROOT / "lean/Manyanlib/Ref/Modules.lean").read_text()
texts = [t.replace("\\\\", "\\") for t in re.findall(r'#guard reads "((?:[^"\\]|\\.)*)"', lean)]
missing = [t for t in texts if squash(t) not in modules]
for t in missing:
    print("not in the standard modules:", t)
print(f"{len(texts) - len(missing)}/{len(texts)} definitions are the standard modules' own")
sys.exit(1 if missing or not texts else 0)
