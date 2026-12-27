import json
b=json.load(open('/tmp/w/tp/baseb.json')); h=json.load(open('/tmp/w/tp/head.json'))
lost=[m for m in b if set(b[m]['proved'])-set(h[m]['proved'])]
tb=sum(v['t'] for v in b.values()); th=sum(v['t'] for v in h.values())
print('modules',len(b),'lost',lost,'proved',sum(len(v['proved']) for v in b.values()),sum(len(v['proved']) for v in h.values()))
print('total base',round(tb,1),'head',round(th,1),f'{100*(th/tb-1):+.1f}%')
sl=sorted(((h[m]['t']/b[m]['t'],m,b[m]['t'],h[m]['t']) for m in b if b[m]['t']>=5),reverse=True)[:6]; print(sl)
print('exit diff',[m for m in h if h[m]['exit']!=b[m]['exit']])
