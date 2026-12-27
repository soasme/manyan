import re,sys
t=open(sys.argv[1],errors='replace').read()
r=[]
for m in re.finditer(r'\[Elab\.command\] \[([0-9.]+)\] [^\n]*\n(?:[^\n]*\n){0,3}?\s*theorem (\S+)',t):
    r.append((round(float(m.group(1)),1),m.group(2)))
d={}
for a,b in r: d[b]=max(a,d.get(b,0))
r=sorted(((a,b) for b,a in d.items()),reverse=True); print(len(r),round(sum(a for a,_ in r),1)); print(r[:10])
print('sorry:',len(re.findall(r'declaration uses .sorry',t)))
