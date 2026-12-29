#!/usr/bin/env python3
"""Each command of the README's Install section is on the site's Installation
page (scripts/_docs_content.py, read as text: it needs no Python-Markdown)."""
import html
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def commands(text):
    """The text's lines without their comments."""
    return [command for line in text.splitlines() if (command := re.split(r"(?:^|\s+)#", line)[0].strip())]


def main():
    readme = (ROOT / "README.md").read_text(encoding="utf-8").split("\n## Install\n")[1].split("\n## ")[0]
    wanted = [c for block in re.findall(r"```sh\n(.*?)```", readme, re.S) for c in commands(block)]
    content = (ROOT / "scripts" / "_docs_content.py").read_text(encoding="utf-8")
    page = content.split('"slug": "get-started/install",')[1].split('"slug": ')[0]
    have = set(commands(html.unescape(re.sub(r"""\{_code\("\w+", f?('''|")|('''|")\)\}""", "\n", page))))
    missing = [c for c in wanted if c not in have]
    assert wanted and not missing, f"README's install lines not on the Installation page: {missing}"
    print("docs                       ok")


if __name__ == "__main__":
    sys.exit(main())
