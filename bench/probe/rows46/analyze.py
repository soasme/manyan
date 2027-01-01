#!/usr/bin/env python3
# usage: analyze.py DIR  -> markdown tables for one tree (DIR = lf or sf) from the raw outputs in DIR
import re, sys
d = sys.argv[1]
probes = [l.rstrip('\n') for l in open('probes.txt') if l.strip()]
def rd(f): return [l.rstrip('\n') for l in open(f'{d}/{f}')]
def split(l):
    i, rest = l.split(' | ', 1)
    inp, rest = rest.rsplit(' | model: ', 1)
    m, p = rest.split(' | proof: ', 1)
    return int(i), inp, m.strip(), p.strip()
pos = {}  # (no, position) -> (model, proof)
for f, name in (('inv.out', 'invariant'), ('assume.out', 'ASSUME'), ('action.out', 'action')):
    for l in rd(f):
        i, inp, m, p = split(l)
        pos[(i, name)] = (m or 'holds', p)
hasn = lambda s: re.search(r'(^|[^A-Za-z_])n([^A-Za-z_]|$)', s)
vin = [p for p in probes if not hasn(p)]
vout, vpr = rd('value.out'), rd('proofvalues.out')
for k, e in enumerate(vin):
    pos[(probes.index(e) + 1, 'value')] = (vout[k], vpr[k])
def definite(m, name):
    if re.match(r'(unknown|undefined|error)', m): return False
    return True
def covered(p): return 'not proved' not in p and bool(re.search(r'\bproved\b', p))
def short(p):
    if 'not proved' in p: return 'not proved: ' + p.split('not proved:', 1)[-1].strip()[:70]
    if 'as written' in p: return 'proved as written'
    if re.search(r'\bproved\b', p): return 'proved'
    return p[:70]
def rowof(no):
    if no in (79, 80, 81): return 'control'
    e = probes[no - 1]
    if '\\E n :' in e: return 4
    if e.startswith('\\E x : x = CHOOSE'): return 4
    if 'CHOOSE' in e and not re.match(r'\\[AE] ', e) : return 6
    if e.startswith('LET') and 'CHOOSE' in e: return 6
    if e.startswith('[') or e.startswith('<<') or e.startswith('('): return 6
    return 4
out = []; stat = {}
for row, title in ((4, 'Row 4: unbounded \\A \\E'), (6, 'Row 6: unbounded CHOOSE'), ('control', 'Controls (bounded forms, rows 3 and 5)')):
    out.append(f'\n#### {title}\n')
    out.append('| # | input | position | model answer | proof line | covered? |')
    out.append('|---|---|---|---|---|---|')
    nopen = 0; unc = []; ndef = 0
    for no in range(1, len(probes) + 1):
        if rowof(no) != row: continue
        for name in ('invariant', 'ASSUME', 'action', 'value'):
            if (no, name) not in pos: continue
            m, p = pos[(no, name)]
            if not definite(m, name):
                nopen += 1; continue
            ndef += 1; c = covered(p)
            if not c: unc.append((no, name, m, p))
            out.append(f'| {no} | `{probes[no-1]}` | {name} | {m[:60]} | {short(p)} | {"yes" if c else "**NO**"} |')
    out.append(f'\n{ndef} definite answers, {len(unc)} uncovered; {nopen} answers unknown/undefined/error (open, count as covered; in the raw outputs).')
    stat[row] = (ndef, unc, nopen)
# row 47: ASSUME position, all probes
out.append('\n#### Row 47: ASSUME (ASSUME position only)\n')
out.append('| # | input | model answer | proof line | covered? | charged to |')
out.append('|---|---|---|---|---|---|')
nd = 0; unc = []; nopen = 0
for no in range(1, len(probes) + 1):
    if (no, 'ASSUME') not in pos: continue
    m, p = pos[(no, 'ASSUME')]
    if not definite(m, 'ASSUME'): nopen += 1; continue
    nd += 1; c = covered(p)
    r = rowof(no)
    if not c: unc.append((no, m, p, r))
    out.append(f'| {no} | `{probes[no-1]}` | {m[:50]} | {short(p)} | {"yes" if c else "**NO**"} | {"" if c else "row " + str(r)} |')
out.append(f'\n{nd} definite ASSUME answers, {len(unc)} uncovered; {nopen} open.')
stat[47] = (nd, unc, nopen)
print('\n'.join(out))
print('\n#### Summary\n')
for r in (4, 6, 'control', 47):
    nd, unc, no = stat[r]
    print(f'- row {r}: {nd} definite, {len(unc)} uncovered, {no} open. Uncovered: ' + ('; '.join(f'#{u[0]} {probes[u[0]-1]} [{u[1] if r!=47 else "ASSUME"}]' for u in unc) or 'none'))
