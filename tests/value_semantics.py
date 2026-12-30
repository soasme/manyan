"""Every assumption of TLC's ValueSemanticsAssume holds, as with TLC; and
with -strict, but those where Manyan answers and TLC gives up, by decision.

usage: value_semantics.py MANYAN

The module and the cases it instances are TLC's test models, ported to
tests/lint/sany/test-model; TLAPS proves each case in their
ValueSemanticsTheorems. Its AssertError assumptions hold where TLC gives
up with the message they name; DECIDED are those where Manyan with
-strict gives the value instead, the one TLAPS proves, as Specifying
Systems 16.1 binds a tuple of names (tests/spec/values/tuple_bound_function.tla,
tuple_binders_left_out.tla), Seq({}) is {<<>>} (book_values.tla) and a
finite set is not Nat or STRING (book_infinite_set.tla): each is checked
to hold. OTHERWISE are those
where it gives up too, with another of TLC's errors: a CHOOSE of no
witness, where TLC's is the set's arity.
"""
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

MODELS = Path(__file__).parent / "lint/sany/test-model"
DECIDED = {
    "CardLazyPredTupleArity", "ChooseTupleEmptyBeforePair", "ChooseTupleExtensional",
    "ChooseTupleMixedAll", "ChooseTupleShort", "ChooseTupleShortBeforeTriple",
    "ChooseTupleSkipPredicate", "ChooseTupleUnaryEmpty", "ChooseTupleWrongArityBeforeWitness",
    "EnumEqLazyPredTupleLong", "ExistsMultiTupleBothLong", "ExistsMultiTupleBothMixed",
    "ExistsMultiTupleFcn", "ExistsMultiTupleFirstLong", "ExistsMultiTupleFirstShort",
    "ExistsMultiTupleMixed", "ExistsMultiTupleNestedEquiv", "ExistsMultiTupleSecondFcn",
    "ExistsMultiTupleSecondLong", "ExistsMultiTupleSecondMixed", "ExistsMultiTupleSecondOfTwoLong",
    "ExistsMultiTupleSecondShort", "ExistsMultiTupleSecondSkipPredicate",
    "ExistsMultiTupleSkipPredicate", "ExistsTupleEmpty", "ExistsTupleFcn",
    "ExistsTupleFilterEquiv", "ExistsTupleLong", "ExistsTupleMixed", "ExistsTupleShort",
    "ExistsTupleSkipPredicate", "FPFcnTupleConstantLong", "FPLazyPredTupleArity",
    "FcnMultiTupleLongDomain", "FcnTupleConstantApplyLong", "FcnTupleConstantApplyShort",
    "FcnTupleConstantEmptyTuple", "FcnTupleConstantLong", "FcnTupleConstantMixed",
    "FcnTupleConstantNested", "FcnTupleConstantShort", "FcnTupleLongDomain", "FcnTupleMixedDomain",
    "FcnTupleShortDomain", "ForallMultiTupleBothLong", "ForallMultiTupleFcn",
    "ForallMultiTupleFirstLong", "ForallMultiTupleFirstShort", "ForallMultiTupleMixed",
    "ForallMultiTupleNestedEquiv", "ForallMultiTupleSecondLong", "ForallMultiTupleSecondMixed",
    "ForallMultiTupleSkipPredicate", "ForallTupleFcn", "ForallTupleFilterEquiv", "ForallTupleLong",
    "ForallTupleMixed", "ForallTupleShort", "ForallTupleSkipPredicate", "LazyPredTupleFcnLong",
    "LazyPredTupleLong", "LazyPredTupleLongNotMember", "LazyPredTupleNested",
    "LazyPredTupleSeqEmpty", "LazyPredTupleSeqLong", "LazyPredTupleSeqShort",
    "LazyPredTupleSeqSkipPredicate", "LazyPredTupleShort", "LazyPredTupleShortNotMember",
    "MapTupleConstantEmptyTuple", "MapTupleConstantLong", "MapTupleConstantMixed",
    "MapTupleConstantShort", "MapTupleFcn", "PredTupleNonSequenceFcn",
    "PredTupleNonSequenceFcnSparse",
    "CardSeqEmpty", "CardSeqEmptyFcnSet", "CardSeqEmptyProduct", "CardSeqEmptyRcdSet",
    "CardSubsetSeqEmpty", "SeqCapEmptyOneEq", "SeqEmptyEq", "SeqEmptyExists",
    "SeqEmptySubsetEnum", "SeqEmptySubsetSelf", "UnionSeqEmpty",
    "NatNeqSingleton", "EmptyNeqNat", "StringNeqEmpty"}
OTHERWISE = {"ChooseTupleNoWitnessEq"}


def check(engine, parts, options):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "ValueSemanticsAssume.tla").write_text("\n".join(parts))
        (Path(tmp) / "ValueSemanticsAssume.cfg").write_text("CONSTANT Model = Model\n")
        (Path(tmp) / "ValueSemanticsCases.tla").write_text((MODELS / "ValueSemanticsCases.tla").read_text())
        run = subprocess.run(engine + options + ["-nowarning", "ValueSemanticsAssume"], cwd=tmp, capture_output=True, text=True, timeout=300)
    held = run.returncode == 0 and "No error has been found" in run.stdout
    count = sum(p.startswith("ASSUME") for p in parts)
    print(f"value semantics{' '.join([''] + options):<8} {count:>6} assumptions {'hold' if held else 'do not hold'}")
    if not held:
        print(run.stdout[-2000:] + run.stderr[-2000:])
    return held


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = str(Path(engine[0]).resolve())
    parts = re.split(r"\n(?=ASSUME )", (MODELS / "ValueSemanticsAssume.tla").read_text())
    kept, decided = [], 0
    for p in parts:
        named = set(re.findall(r"\w+", p)) if p.startswith("ASSUME AssertError(") else set()
        if named & DECIDED:
            name = (named & DECIDED).pop()
            kept.append("ASSUME " + re.search(rf"\b{name}(\([^)]*\))?", p).group(0))
            decided += 1
        elif not named & OTHERWISE:
            kept.append(p)
    if decided != len(DECIDED) or len(parts) - len(kept) != len(OTHERWISE):
        sys.exit(f"value semantics: {decided} assumptions decided, not {len(DECIDED)}")
    held = check(engine, parts, [])
    sys.exit(not (check(engine, kept, ["-strict"]) and held))


main()
