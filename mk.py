import re,sys
src=open('/tmp/out/LP.lean').read().split('\n')
hold=[i for i,l in enumerate(src) if re.match(r'theorem \S+_holds\b',l)]
dec=re.compile(r'^(theorem|def|noncomputable def|abbrev|instance|lemma)\s+(\S+)')
def back(i):
    # move i to the start of a docstring/attribute lines directly above
    while i>0 and (src[i-1].rstrip().endswith('-/') or src[i-1].startswith('@[') or src[i-1].rstrip().endswith(' in')):
        j=i-1
        if src[j].rstrip().endswith('-/'):
            while not src[j].lstrip().startswith('/-'): j-=1
        i=j
    return i
def build(upto):  # upto: exclusive line idx, or None
    out=[];n=len(src) if upto is None else upto
    for i in range(n):
        l=src[i]
        if i==7: out+=['set_option profiler true','set_option profiler.threshold 2000','set_option Elab.async false']
        m=dec.match(l)
        if m and i>8:
            if back(i)==i or True:
                pass
            if i==back(i) or any(back(j)==i for j in ()):
                pass
        if i in starts:
            out.append('#print "@@ %d %s"'%(i+1,starts[i]))
        if False:
            if False:
                out.append('#print "@@ %d %s"'%(i+1,m.group(2)))
        out.append(l)
    return '\n'.join(out)+'\n'
starts={}
for i,l in enumerate(src):
    m=dec.match(l)
    if m and i>8: starts.setdefault(back(i),m.group(2))
# note: line 8 (index 7) is after the 7 imports
for k in (5,10,15,20):
    up=back(hold[k]) if k<20 else None   # cut before the (k+1)th _holds block
    open('/tmp/out/LP_prof_%d.lean'%k,'w').write(build(up))
print(hold)
