#!/usr/bin/env python3
"""Put `#eval` markers before each top-level declaration: the last marker printed names the one that is running."""
import re, sys
t = open(sys.argv[1]).read()
pat = re.compile(r'^(?:/--(?:(?!-/).)*?-/\n)?(?:set_option [^\n]* in\n)?(?:private |noncomputable |protected )*(?:theorem|lemma|def|instance|abbrev)\s+(\S+)', re.M | re.S)
out, last = [], 0
for m in pat.finditer(t):
    out.append(t[last:m.start()])
    out.append('#eval do let t ← IO.monoMsNow; IO.println s!"@@ %s {t}"\n' % m.group(1).replace('"', ''))
    last = m.start()
out.append(t[last:])
open(sys.argv[2], 'w').write(''.join(out))
