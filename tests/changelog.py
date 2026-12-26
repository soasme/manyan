"""scripts/changelog.py: a release takes the Unreleased entries, then changes/*.md by PR number."""
import datetime
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from changelog import release

OLD = "2026-01-01 0.1.0:\n\n- The first.\n"

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "CHANGELOG.md").write_text("Unreleased:\n\n- Kept (#1).\n" + OLD)
    (root / "changes").mkdir()
    (root / "changes/10.md").write_text("- Ten (#10).\n")
    (root / "changes/9.md").write_text("- Nine, on\n  two lines (#9).\n")
    release(root, "0.2.0", datetime.date(2026, 2, 3))
    got = (root / "CHANGELOG.md").read_text()
    want = "2026-02-03 0.2.0:\n\n- Kept (#1).\n- Nine, on\n  two lines (#9).\n- Ten (#10).\n" + OLD
    assert got == want, got
    assert not list((root / "changes").iterdir())
    try:
        release(root, "0.3.0", datetime.date(2026, 2, 4))
    except SystemExit:
        pass
    else:
        raise AssertionError("a release with no entries")
    assert (root / "CHANGELOG.md").read_text() == want
print("changelog.py: passed")
