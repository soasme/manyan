import re,sys
f=sys.argv[1]; srcf=sys.argv[2]
src=open(srcf).read().split('\n')
cur=None; rows=[]; sorry=[]
for l in open(f,errors='replace'):
    l=l.rstrip('\n')
    m=re.match(r'@@ (\d+) (\S+)',l)
    if m: cur=m.group(2); continue
    m=re.match(r'(type checking|tactic execution of (\S+)|[a-z ]+?) took ([\d.]+)(ms|s)',l)
    if m:
        t=float(m.group(3))/(1000 if m.group(4)=='ms' else 1)
        rows.append((cur,m.group(1),t))
    m=re.match(r'\S+:(\d+):\d+: warning: declaration uses `sorry`',l)
    if m: sorry.append((int(m.group(1)),cur))
for r in sorted(rows,key=lambda r:-r[2]): print('%7.2f %s | %s'%(r[2],r[0],r[1]))
print('--sorry')
for ln,c in sorry: print(ln,c,'|',src[ln-1][:60])
