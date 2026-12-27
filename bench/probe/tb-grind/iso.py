import sys,re
keep=set(sys.argv[2].split(',')); out=sys.argv[1]
L=open('/tmp/w/LP.lean').read().split('\n'); cur=None; r=[]
for l in L:
    m=re.match(r'theorem (\S+)',l)
    if m: cur=m.group(1)
    if l.startswith('  first |') and cur not in keep: l='  sorry'
    r.append(l)
open(out,'w').write('\n'.join(r))
