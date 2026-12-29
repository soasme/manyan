#!/usr/bin/env python3
"""The FTLC plugins' warnings that the baseline does not accept fail.

A warning is its file, message and source line, not its line number, which
changes with any edit above it. The baseline has one tab-separated line for
each accepted warning, under a comment saying why it is accepted. A line
whose file is * accepts every warning whose message has its second field.

Usage: ftlc_report.py REPORT BASELINE [--bless]
--bless rewrites the baseline, keeping what it has; a new warning goes under
"# REASON?", to be given one.
"""

import collections
import re
import sys

WARNING = re.compile(r"^(\S+?):(\d+):\d+: warning: (.*) \[-Wplugin")


def warnings(report):
    """Each warning's key, and where it is."""
    sources, found = {}, []
    with open(report) as f:
        for line in f:
            if m := WARNING.match(line):
                file, n, message = m[1], int(m[2]), m[3]
                if file not in sources:
                    with open(file) as s:
                        sources[file] = s.read().split("\n")
                # A cycle's other functions change as one joins it.
                message = re.sub(r" can reach itself by .*: how deep", " can reach itself: how deep", message)
                found.append(((file, message, sources[file][n - 1].strip()), f"{file}:{n}: {message}"))
    return found


def main():
    report, baseline = sys.argv[1], sys.argv[2]
    found = warnings(report)
    with open(baseline) as f:
        lines = f.read().splitlines()
    entries = [tuple(x.split("\t", 2)) for x in lines if x and not x.startswith("#")]
    groups = [e[1] for e in entries if e[0] == "*"]
    accepted = collections.Counter(e for e in entries if e[0] != "*")
    new = []
    for key, where in found:
        if any(group in key[1] for group in groups):
            continue
        if accepted[key]:
            accepted[key] -= 1
        else:
            new.append((key, where))
    gone = +accepted
    if "--bless" in sys.argv:
        kept = []
        for x in lines:
            key = tuple(x.split("\t", 2))
            if not x.startswith("#") and gone[key]:
                gone[key] -= 1
            else:
                kept.append(x)
        if new:
            kept += ["# REASON?"] + ["\t".join(key) for key, _ in new]
        with open(baseline, "w") as f:
            f.write("\n".join(kept) + "\n")
        return
    for _, where in new:
        print(f"new: {where}")
    if gone:
        print(f"{sum(gone.values())} accepted warnings are gone: --bless removes them")
    print(f"{len(found)} plugin warnings, {len(new)} new")
    sys.exit(1 if new else 0)


if __name__ == "__main__":
    main()
