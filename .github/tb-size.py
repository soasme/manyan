#!/usr/bin/env python3
"""Where the bytes of a generated Lean file are: per top-level declaration, grouped by kind."""
import re, sys, collections
text = open(sys.argv[1]).read()
starts = [m.start() for m in re.finditer(r'^(?:/--.*?-/\n)?(?:set_option [^\n]* in\n)?(?:private |noncomputable |protected )*(?:theorem|lemma|def|instance|abbrev|example|namespace|end|open|section|variable)\b', text, re.M | re.S)]
starts.append(len(text))
decls = []
for a, b in zip(starts, starts[1:]):
    s = text[a:b]
    m = re.search(r'(?:theorem|lemma|def|instance|abbrev)\s+(\S+)', s)
    decls.append((m.group(1) if m else s.split('\n')[0][:40], len(s.encode()), s.count('\n') + 1, s))
def kind(n):
    for p, k in (('lookup_', 'lookup lemma'), ('D_later', 'D_later'), ('D_nodup', 'D_nodup'), ('I0_', 'instance check I0'), ('sem_eq', 'sem_eq')):
        if n.startswith(p) or n.startswith('«' + p): return k
    if n in ('D', 'fm', 'fm_defs', 'W_eq'): return 'definitions/flat: ' + n
    for suf, k in (('_spec', 'spec'), ('_toLtl', 'toLtl'), ('_steps', 'steps'), ('_holds', 'holds')):
        if n.endswith(suf): return k
    if re.search(r'_\d', n) or n.startswith('h_'): return 'step lemmas'
    return 'other'
by = collections.Counter(); cnt = collections.Counter(); ln = collections.Counter()
for n, b, l, _ in decls:
    k = kind(n); by[k] += b; cnt[k] += 1; ln[k] += l
print(f"total {len(text.encode())} bytes, {text.count(chr(10))+1} lines, {len(decls)} declarations\n")
print("| kind | decls | bytes | % | lines |\n|---|---|---|---|---|")
for k, b in by.most_common(): print(f"| {k} | {cnt[k]} | {b} | {100*b/len(text.encode()):.1f} | {ln[k]} |")
print("\nlargest declarations:\n| name | bytes | lines |\n|---|---|---|")
for n, b, l, _ in sorted(decls, key=lambda d: -d[1])[:15]: print(f"| {n[:60]} | {b} | {l} |")
# inside the proof declarations: what the text is made of
kw = ['simp only', 'rcases', 'cases ', 'by_cases', 'intro', 'exact', 'refine', 'rw ', 'decide', 'omega', 'constructor', 'first', 'all_goals', 'UNCHANGED', 'lookup_']
proof = [d for d in decls if kind(d[0]) in ('steps', 'spec', 'holds', 'toLtl', 'step lemmas')]
tot = collections.Counter()
for _, _, _, s in proof:
    for k in kw: tot[k] += s.count(k)
print("\nin proof declarations (", sum(d[1] for d in proof), "bytes ): occurrences\n", dict(tot))
# lookup_ names inside simp sets: bytes spent on repeating them
rep = sum(len(m.group(0)) for _, _, _, s in proof for m in re.finditer(r'«lookup_[^»]*»', s))
print("bytes of «lookup_…» references in proof declarations:", rep)
# repeated lines: the biggest duplicated long lines
c = collections.Counter(l.strip() for l in text.split('\n') if len(l.strip()) > 60)
dup = sum(len(l) * (n - 1) for l, n in c.items() if n > 1)
print("bytes in repeated long lines (copies beyond the first):", dup)
for l, n in sorted(c.items(), key=lambda t: -len(t[0]) * (t[1] - 1))[:5]: print(f"  x{n} {len(l)}b {l[:100]}")
