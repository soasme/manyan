"""Head CHANGELOG.md with a release, from its Unreleased entries and changes/*.md, which this deletes.

usage: changelog.py VERSION
"""
import datetime
import re
import sys
from pathlib import Path


def release(root: Path, version: str, date: datetime.date) -> None:
    log = root / "CHANGELOG.md"
    text = log.read_text(encoding="utf-8")
    last = re.search(r"^\d{4}-\d\d-\d\d \S+:$", text, re.M).start()  # the newest release
    fragments = sorted((root / "changes").glob("*.md"), key=lambda p: (len(p.name), p.name))  # by PR number
    entries = [text[:last].removeprefix("Unreleased:"), *(f.read_text(encoding="utf-8") for f in fragments)]
    body = "\n".join(e.strip() for e in entries if e.strip())
    if not body:
        sys.exit("nothing to release")
    log.write_text(f"{date} {version}:\n\n{body}\n{text[last:]}", encoding="utf-8")
    for f in fragments:
        f.unlink()


if __name__ == "__main__":
    if len(sys.argv) != 2 or not sys.argv[1]:
        sys.exit(__doc__)
    release(Path(__file__).resolve().parent.parent, sys.argv[1], datetime.date.today())
