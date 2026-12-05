"""Port SANY's tests in tlaplus/tlaplus to tests/lint/sany.

usage: sany_port.py TLAPLUS_SOURCE COMMUNITY_MODULES

TLAPLUS_SOURCE is a checkout of tlaplus/tlaplus at REV, the commit the
pinned tla2tools.jar is built from; COMMUNITY_MODULES the unpacked
release of tlaplus/CommunityModules on SANY's class path (Makefile's
COMMUNITY). Each module SANY's tests parse becomes a lint test at the
path of its source under tlatools/org.lamport.tlatools, with the modules
it uses in NAME.files:

- test/tla2sany/corpus/FILE.txt, the syntax corpus: each of its tests,
  as corpus/FILE/NAME.tla, NAME the test's name in snake case;
- test/tla2sany/semantic/corpus and error_corpus: each test module, as is;
- the modules the Java tests build from strings: OperatorPrecedenceTests'
  every pair of operators and TestLevelChecking's, ParseErrorTests'
  every case, as CLASS/case_INDEX.tla with JUnit's index, and each
  @Test method's module of TestErrorMessageFormatting,
  TestSubexpressionSelectors and TestInstanceNode, as CLASS/METHOD.tla;
- test-model: each module, as is, with the modules it uses from its
  directory, from test-model, or from the Community Modules.

A generated module is renamed after its test and begins with a line
naming its source. OperatorAssociativityTests' cases are
OperatorPrecedenceTests' pairs of an operator with itself; the other
tests (the tokenizer, ProofTests and IncrementalSyntaxParseTests, which
parse fragments with the parser's internals, the XML exporter, the API)
test SANY's Java interfaces, not a module's outcome; nor do the tests
SKIP names, each for its reason. The expected outcomes are then SANY's
own: make bless-lint ONLY=sany/.
"""
import functools
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "tests/lint/sany"
REV = "5073dc59fc5b1e90558b178f034f910a0d1aab2d"
# The tests left out, and why: each a known gap or a decision of docs/manual.md.
PLUSCAL = "SANY translates the PlusCal algorithm again and reports how its translation differs"
PROOF_LEVEL = "proof steps and ASSUME/PROVE are not level-checked"
ORDER = "both reject the module; SANY reports an error later in it first"
SANY_BUG = "SANY accepts what TLA+ does not, its bug"
SKIP = {
    **{f"test-model/{name}": PLUSCAL for name in [
        "DepthFirstTerminate", "DistBakery", "DistBakery3aAuxMC", "TESpecTest/TESpecPlusCalTest",
        *(f"pcal/{name}" for name in [
            "CDiningPhilosophers", "CMultiprocDefine", "CallReturn2", "DetlefSpec", "Detlefs", "DiningPhilosophers",
            "Either5", "FairSeq", "FairSeq2", "FastMutex", "FastMutex2", "FastMutex3", "Fischer", "Github1524",
            "MPFactorial", "MPFactorial2", "MPNoParams", "MultiProc2", "NestedMacros", "ReallySimpleMultiProc",
            "SemaphoreMutex", "SimpleMultiProc", "TestReplace", "ULCallReturn1", "ULEuclid", "ULFactorial2",
            "ULQuicksortMacro", "bug_05_12_10a"])]},
    **{f"tla2sany/semantic/error_corpus/{name}_Test": PLUSCAL for name in ["W4803", "W4804", "W4805"]},
    **{f"tla2sany/semantic/error_corpus/{name}_Test": PROOF_LEVEL for name in [
        "E4352_Have", "E4352_Take", "E4352_Witness", "E4353", "E4354", "E4356"]},
    "tla2sany/semantic/error_corpus/E4223_Test": "a submodule named as a module it extends is not an error",
    "tla2sany/corpus/proofs/proof_by_qed": ORDER,
    "tla2sany/corpus/subexpressions/proof_step_id_subexpression_tree_navigation": ORDER,
    "tla2sany/corpus/labels/label_with_subexpression_prefix_gh_tlaplus_tlaplus_885": SANY_BUG,
    "tla2sany/corpus/quantification/empty_tuple_quantification_gh_tlaplus_tlaplus_888": SANY_BUG,
}


def java_strings(code):
    """The Java string literals of code, unescaped and concatenated."""
    escape = {"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f", "0": "\0"}
    return "".join(re.sub(r"\\(u[0-9a-fA-F]{4}|.)",
                          lambda m: chr(int(m.group(1)[1:], 16)) if len(m.group(1)) == 5
                          else escape.get(m.group(1), m.group(1)), s)
                   for s in re.findall(r'"((?:[^"\\]|\\.)*)"', code))


def literals(code):
    return [java_strings(s) for s in re.findall(r'"(?:[^"\\]|\\.)*"', code)]


def write(path, text, directories):
    """Write the test path, with the modules text uses in path's NAME.files."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    seen = {}
    for name in uses(text):
        resolve(name, directories, seen)
    seen.pop(path.stem, None)
    for name, origin in seen.items():
        (path.with_suffix(".files")).mkdir(exist_ok=True)
        shutil.copy(origin, path.with_suffix(".files") / f"{name}.tla")


def uses(text):
    text = re.sub(r"\(\*.*?\*\)|\\\*[^\n]*", "", text, flags=re.S)
    for names in re.findall(r"\bEXTENDS\s+(\w+(?:\s*,\s*\w+)*)", text):
        yield from re.findall(r"\w+", names)
    yield from re.findall(r"\bINSTANCE\s+(\w+)", text)


@functools.cache
def listing(directory):
    return {p.name: p for p in directory.glob("*.tla")}


def module_file(directory, name):
    """The file of module name in directory: named so, or else in another case,
    as SANY finds it on the case-insensitive file systems tlaplus's tests are
    written on (test-model/suite's test208 instantiates Test1, in test1.tla)."""
    files = listing(directory)
    return files.get(f"{name}.tla") or next((p for n, p in sorted(files.items()) if n.lower() == f"{name}.tla".lower()), None)


def resolve(name, directories, seen):
    """The modules name is, from the first of directories that has it, and those it uses."""
    if name in seen:
        return
    path = next(filter(None, (module_file(d, name) for d in directories)), None)
    if path is None:
        return
    seen[name] = path
    for other in uses(path.read_text()):
        resolve(other, directories, seen)


def generated(source, case, name, text):
    """A module SANY's test builds, as test name: renamed, its origin on a first line."""
    text = re.sub(r"(MODULE\s+)Test\b", rf"\g<1>{name}", text, count=1)
    return f"\\* SANY: {source}, {case}\n{text}"


def snake(text):
    return re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")


def corpus(base):
    header = re.compile(r"^===+\|\|\|\r?\n(.*?)\r?\n===+\|\|\|\r?\n", re.M | re.S)
    separator = re.compile(r"^---+\|\|\|\r?\n", re.M)
    for file in sorted((base / "test/tla2sany/corpus").rglob("*.txt")):
        content = file.read_text()
        relative = file.relative_to(base).with_suffix("")
        names = set()
        for found in header.finditer(content):
            title = found.group(1).splitlines()[0].strip()
            text = content[found.end():separator.search(content, found.end()).start()]
            name = snake(title)
            while name in names:
                name += "_"
            names.add(name)
            yield relative / name, generated(f"{file.relative_to(base)}", f'"{title}"', name, text), []


def precedence(base):
    """OperatorPrecedenceTests' cases: every pair of operators, each of their symbols."""
    source = "test/tla2sany/parser/OperatorPrecedenceTests.java"
    code = (base / source).read_text()
    operators = [(fix, literals(symbols)) for fix, symbols in
                 re.findall(r"new Operator\(FixKind\.(\w+), new String\[\] \{(.*?)\}", code)]
    forms = {("PREFIX", "PREFIX"): "{} {} A", ("PREFIX", "INFIX"): "{} A {} B", ("PREFIX", "POSTFIX"): "{} A {}",
             ("INFIX", "PREFIX"): "A {} {} B", ("INFIX", "INFIX"): "A {} B {} C", ("INFIX", "POSTFIX"): "A {} B {}",
             ("POSTFIX", "INFIX"): "A {} {} B", ("POSTFIX", "POSTFIX"): "A {} {}"}
    index = 0
    for fix1, symbols1 in operators:
        for fix2, symbols2 in operators:
            if (fix1, fix2) == ("POSTFIX", "PREFIX"):
                continue
            for symbol1 in symbols1:
                for symbol2 in symbols2:
                    expression = forms[fix1, fix2].format(symbol1, symbol2)
                    name = f"case_{index:05}"
                    text = f"---- MODULE Test ----\nASSUME {expression} \n===="
                    yield Path(source).with_suffix("") / name, generated(source, f"case {index}: {expression}",
                                                                         name, text), []
                    index += 1


def cases(base, source, pattern, module):
    """The cases of a parameterized Java test, the strings of each a module."""
    code = re.sub(r"/\*.*?\*/", "", (base / source).read_text(), flags=re.S)
    for index, found in enumerate(re.finditer(pattern, code)):
        name = f"case_{index:02}"
        text = module(literals(found.group(1)))
        yield Path(source).with_suffix("") / name, generated(source, f"case {index}: {literals(found.group(1))[0]}",
                                                             name, text), []


def methods(base, source):
    """The module each @Test method of a Java test builds from strings."""
    code = (base / source).read_text()
    for found in re.finditer(r"@Test\s+public void (\w+)\(\)[^{]*\{(.*?)\n\t?\}", code, flags=re.S):
        name, body = found.groups()
        processed = re.search(r'process\(((?:"(?:[^"\\]|\\.)*"\s*\+?\s*)+)\)', body)
        built = re.search(r'String module = (.*?);', body, flags=re.S)
        if processed:
            text = "---- MODULE Test ----\n" + java_strings(processed.group(1)) + "\n====\n"
        elif built:
            text = java_strings(built.group(1).replace("moduleName", '"Test"'))
        else:
            continue
        yield Path(source).with_suffix("") / name, generated(source, name, name, text), []


def files(base, directory, pattern, *library):
    for path in sorted((base / directory).rglob(pattern)):
        yield path.relative_to(base).with_suffix(""), path.read_text(), [path.parent, *library]


def main():
    base = Path(sys.argv[1]) / "tlatools/org.lamport.tlatools"
    community = Path(sys.argv[2])
    head = subprocess.run(["git", "-C", sys.argv[1], "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != REV:
        sys.exit(f"{sys.argv[1]} is at {head}, not {REV}")
    level = "---- MODULE Test ----\nCONSTANT c\nVARIABLE x\nop == {}\n===="
    tests = [
        *corpus(base),
        *files(base, "test/tla2sany/semantic/corpus", "*.tla"),
        *files(base, "test/tla2sany/semantic/error_corpus", "*Test.tla"),
        *precedence(base),
        *cases(base, "test/tla2sany/semantic/TestLevelChecking.java",
               r"new LevelCheckingTestCase\((\"(?:[^\"\\]|\\.)*\")", lambda s: level.format(s[0])),
        *cases(base, "test/tla2sany/parser/ParseErrorTests.java",
               r"new ParseErrorTest\((\"(?:[^\"\\]|\\.)*\")", lambda s: f"---- MODULE Test ----\n{s[0]}\n===="),
        *methods(base, "test/tla2sany/semantic/TestErrorMessageFormatting.java"),
        *methods(base, "test/tla2sany/semantic/TestSubexpressionSelectors.java"),
        *methods(base, "test/tla2sany/semantic/TestInstanceNode.java"),
        *files(base, "test-model", "*.tla", base / "test-model"),
    ]
    for old in list(OUT.rglob("*")) if OUT.exists() else []:
        if old.is_file() and old.suffix != ".out":
            old.unlink()
    tests = [(relative.relative_to("test") if relative.parts[0] == "test" else relative, text, directories)
             for relative, text, directories in tests]
    tests = [test for test in tests if test[0].as_posix() not in SKIP]
    for relative, text, directories in tests:
        write(OUT / relative.with_suffix(".tla"), text, directories + [community])
    for out in OUT.rglob("*.out"):
        if not out.with_suffix(".tla").exists():
            out.unlink()
    for directory in sorted(OUT.rglob("*"), reverse=True):
        if directory.is_dir() and not any(directory.iterdir()):
            directory.rmdir()
    print(len(tests), "tests in", OUT.relative_to(ROOT))


if __name__ == "__main__":
    main()
