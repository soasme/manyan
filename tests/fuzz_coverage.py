"""How much of TLA+ a fuzzer's models write, read from SANY's syntax trees.

usage: fuzz_coverage.py --tlc "TLC CMD" DIR... [--jobs J]

Each DIR holds models, one directory each with M.tla and M.cfg and the
modules beside them (fuzz_joints.py --write DIR writes such). Printed: the
constructs, operators, property kinds and configuration features that any
model writes, those none does, and how many models write each; and the pairs
of a construct directly inside another.
"""
import argparse
import collections
import concurrent.futures
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

# SANY's built-in operators, by its names for them.
BUILTIN = """= /= ' \\lnot \\land \\lor => \\equiv \\in \\notin \\subseteq \\intersect \\union \\ SUBSET UNION DOMAIN
[] <> ~> -+-> \\cdot ENABLED UNCHANGED STRING BOOLEAN TRUE FALSE $AngleAct $BoundedChoose $BoundedExists
$BoundedForall $CartesianProd $Case $ConjList $DisjList $Except $FcnApply $FcnConstructor $IfThenElse
$NonRecursiveFcnSpec $Pair $RcdConstructor $RcdSelect $RecursiveFcnSpec $Seq $SetEnumerate $SetOfAll $SetOfFcns
$SetOfRcds $SF $SquareAct $SubsetOf $TemporalExists $TemporalForall $Tuple $UnboundedChoose $UnboundedExists
$UnboundedForall $WF""".split()
STANDARD = {
    "Integers": "+ - * ^ \\div % .. \\leq \\geq < > -. Nat Int",
    "Sequences": "Seq Len \\o Append Head Tail SubSeq SelectSeq",
    "FiniteSets": "IsFiniteSet Cardinality",
    "TLC": ":> @@ Print PrintT Assert JavaTime TLCGet TLCSet Permutations SortSeq RandomElement Any ToString TLCEval",
    "Bags": "IsABag BagToSet SetToBag BagIn EmptyBag \\oplus \\ominus BagUnion \\sqsubseteq SubBag BagOfAll BagCardinality CopiesIn",
    "community": "FoldSet SumSet FoldFunction Range FoldLeft Reverse SetToSeq",
}
SYNTAX = ["number", "string", "LET", "@", "LAMBDA", "operator argument", "operator parameter applied", "user operator",
          "user infix operator", "tuple bound", "several bounds", "INSTANCE", "ASSUME", "RECURSIVE", "LET RECURSIVE"]
PROPERTY = ["[]P", "<>P", "[]<>P", "<>[]P", "P ~> Q", "[][A]_v", "[]<><<A>>_v", "<>[][A]_v", "WF", "SF",
            "boolean of temporal", "quantified temporal", "constant conjunct of temporal", "LET temporal",
            "ENABLED in a property", "operator of temporal"]
CONFIG = {"INIT/NEXT": r"^INIT ", "SPECIFICATION": r"^SPECIFICATION ", "INVARIANT": r"^INVARIANT ",
          "PROPERTY": r"^PROPERTY ", "several PROPERTY": r"^PROPERTY [\s\S]*^PROPERTY ", "CONSTRAINT": r"^CONSTRAINT ",
          "ACTION_CONSTRAINT": r"^ACTION_CONSTRAINT ", "VIEW": r"^VIEW ", "SYMMETRY": r"^SYMMETRY ", "ALIAS": r"^ALIAS ",
          "POSTCONDITION": r"^POSTCONDITION ", "CHECK_DEADLOCK": r"^CHECK_DEADLOCK ", "constant value": r"^CONSTANTS?\s.*=",
          "model values": r"^CONSTANTS?\s.*\{\w", "C <- D": r"^CONSTANTS?\s.*<- \w+ *$", "D <- [M] E": r"<- \[\w+\]"}
TEMPORAL = {"[]", "<>", "~>", "$SquareAct", "$AngleAct", "$WF", "$SF"}
BOOLEANS = {"\\land", "\\lor", "=>", "\\lnot", "\\equiv", "$ConjList", "$DisjList"}


class Tree:
    """SANY's tree of module M: the constructs its definitions write, and their pairs."""

    def __init__(self, root):
        self.entries = {e.findtext("UID"): e[1] for e in root.find("context")}
        self.constructs, self.pairs = set(), set()
        self.bodies = {}   # definition name -> the pairs of its body
        module = next(k for k in self.entries.values() if k.tag == "ModuleNode" and k.findtext("uniquename") == "M")
        for child in module:
            if child.tag == "UserDefinedOpKindRef":
                d = self.entries[child.findtext("UID")]
                if d.findtext("location/filename") == "M" and d.find("body") is not None:
                    before, self.pairs = self.pairs, set()
                    self.walk(d.find("body")[0], None)
                    self.bodies[d.findtext("uniquename")] = self.pairs
                    self.pairs |= before
            elif child.tag == "InstanceNode":
                self.constructs.add("INSTANCE")
                for e in child.iter("OpApplNode"):
                    self.walk(e, "INSTANCE")
            elif child.tag.startswith("Assume"):
                self.constructs.add("ASSUME")
                a = self.entries[child.findtext("UID")] if child.tag.endswith("Ref") else child
                if a.find("body") is not None:
                    self.walk(a.find("body")[0], "ASSUME")

    def add(self, label, parent):
        self.constructs.add(label)
        self.pairs.add((parent or "definition", label))

    def walk(self, node, parent):
        if node.tag in ("NumeralNode", "StringNode"):
            self.constructs.add("number" if node.tag == "NumeralNode" else "string")
        elif node.tag == "AtNode":
            self.add("@", parent)
        elif node.tag == "LetInNode":
            self.add("LET", parent)
            self.walk(node.find("body")[0], "LET")
            for ref in node.find("opDefs"):
                d = self.entries[ref.findtext("UID")]
                if d.find("body") is not None:
                    self.walk(d.find("body")[0], "LET")
        elif node.tag == "OpArgNode":
            ref = node.find("argument")[0]
            d = self.entries[ref.findtext("UID")]
            label = "LAMBDA" if d.findtext("uniquename") == "LAMBDA" else "operator argument"
            self.add(label, parent)
            if label == "LAMBDA":
                self.walk(d.find("body")[0], label)
        elif node.tag == "SubstInNode":
            self.walk(node.find("body")[0], parent)
        elif node.tag == "OpApplNode":
            ref = node.find("operator")[0]
            d = self.entries[ref.findtext("UID")]
            name = d.findtext("uniquename")
            operands = list(node.find("operands"))
            label = None
            if d.tag == "BuiltInKind":
                label = name
            elif d.tag == "UserDefinedOpKind":
                if d.findtext("location/filename") in ("M", "N"):
                    label = "user infix operator" if not re.match(r"\w", name) else "user operator"
                    if not operands:
                        label = None
                else:
                    label = name
            elif d.tag == "FormalParamNode" and operands:
                label = "operator parameter applied"
            if label:
                self.add(label, parent)
            bound = node.find("boundSymbols")
            if bound is not None:
                for b in bound:
                    if b.find("tuple") is not None:
                        self.constructs.add("tuple bound")
                    if len(b.findall("FormalParamNodeRef")) > 1 or len(bound) > 1:
                        self.constructs.add("several bounds")
                    for e in b:
                        if e.tag.endswith("Node"):
                            self.walk(e, label or parent)
            for o in operands:
                if o.tag == "OpApplNode" or o.tag.endswith("Node"):
                    self.walk(o, label or parent)


def property_kinds(pairs):
    """The kinds of property the pairs of a property's body show."""
    has = lambda *labels: any(c in labels for _, c in pairs)
    inside = lambda p, c: any(a == p and b in c for a, b in pairs)
    boxed_angle = inside("[]", {"<>"}) and inside("<>", {"$AngleAct"})
    return [kind for kind, found in {
        "[]P": has("[]"), "<>P": has("<>"), "[]<>P": inside("[]", {"<>"}), "<>[]P": inside("<>", {"[]"}), "P ~> Q": has("~>"),
        "[][A]_v": has("$SquareAct"), "[]<><<A>>_v": boxed_angle, "<>[][A]_v": inside("[]", {"$SquareAct"}) and has("<>"),
        "WF": has("$WF"), "SF": has("$SF"), "boolean of temporal": any(a in BOOLEANS and b in TEMPORAL for a, b in pairs),
        "quantified temporal": any(a in ("$BoundedForall", "$BoundedExists") and b in TEMPORAL for a, b in pairs),
        "constant conjunct of temporal": any(c in BOOLEANS for _, c in pairs) and has("FALSE", "TRUE") and has(*TEMPORAL),
        "LET temporal": inside("LET", TEMPORAL), "ENABLED in a property": has("ENABLED"),
        "operator of temporal": inside("user operator", TEMPORAL),
    }.items() if found]


def measure(directory, classpath):
    """(constructs, pairs, property kinds, config features) of the model, or None where SANY rejects it."""
    java, cp = classpath
    xml = subprocess.run([java, "-Xmx512m", "-XX:+UseSerialGC", "-cp", cp, "tla2sany.xml.XMLExporter", "-o", "M.tla"],
                         cwd=directory, capture_output=True, text=True).stdout
    if not xml.startswith("<?xml"):
        return None
    tree = Tree(ET.fromstring(xml.encode()))
    cfg = (directory / "M.cfg").read_text()
    config = [f for f, pattern in CONFIG.items() if re.search(pattern, cfg, re.M)]
    if len(re.findall(r"^INVARIANT ", cfg, re.M)) > 1:
        config.append("several INVARIANT")
    module = (directory / "M.tla").read_text()
    constructs = tree.constructs | {w for w in ("RECURSIVE", "LET RECURSIVE")
                                    if re.search(rf"^{w}\b" if w == "RECURSIVE" else w, module, re.M)}
    kinds = set()
    for name in re.findall(r"^PROPERT(?:Y|IES)\s+(\w+)", cfg, re.M):
        kinds.update(property_kinds(tree.bodies.get(name, set())))
    return constructs, tree.pairs, kinds, set(config)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directories", nargs="+", type=Path)
    parser.add_argument("--tlc", required=True)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    words = args.tlc.split()
    classpath = words[0], words[words.index("-cp") + 1]
    models = [m for d in args.directories for m in sorted(d.iterdir()) if (m / "M.tla").exists()]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        measured = [m for m in pool.map(lambda d: measure(d, classpath), models)]
    accepted = [m for m in measured if m]
    print(f"{len(accepted)}/{len(models)} models accepted by SANY")
    counts = [collections.Counter(x for m in accepted for x in m[i]) for i in range(4)]
    grammar = [("built-in operators", BUILTIN, counts[0]),
               ("standard-module operators", " ".join(STANDARD.values()).split(), counts[0]),
               ("other syntax", SYNTAX, counts[0]), ("property kinds", PROPERTY, counts[2]),
               ("config features", list(CONFIG) + ["several INVARIANT"], counts[3])]
    for title, universe, count in grammar:
        used = [x for x in universe if count[x]]
        print(f"{title}: {len(used)}/{len(universe)}; missing: {' | '.join(x for x in universe if not count[x]) or 'none'}")
    print(f"pairs of a construct inside another: {len(counts[1])}, "
          f"{sum(n >= 10 for n in counts[1].values())} of them in 10 models or more")
    for title, universe, count in grammar:
        print(f"--- models that write each of the {title}")
        print("; ".join(f"{x} {count[x]}" for x in universe if count[x]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
