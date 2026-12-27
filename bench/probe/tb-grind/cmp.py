import json,sys
b=json.load(open('/tmp/w/tp/base.json')); h=json.load(open(f'/tmp/w/tp/{sys.argv[1]}.json'))
lost=[(m,sorted(set(b[m]['proved'])-set(h[m]['proved']))) for m in b if set(b[m]['proved'])-set(h[m]['proved'])]
gain=[(m,sorted(set(h[m]['proved'])-set(b[m]['proved']))) for m in b if set(h[m]['proved'])-set(b[m]['proved'])]
tb=sum(v['t'] for v in b.values()); th=sum(v['t'] for v in h.values())
print('lost',lost); print('gain',gain); print('total',round(tb,1),round(th,1),f'{100*(th/tb-1):+.1f}%')
slow=sorted(((h[m]['t']-b[m]['t'],m,b[m]['t'],h[m]['t']) for m in b),reverse=True)[:5]; print('slowest deltas',slow)
print('errors',[m for m in h if h[m]['exit']!=b[m]['exit']])
