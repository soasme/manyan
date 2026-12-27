#!/usr/bin/env python3
# tp.py TAG : compile each committed tests/prove module, record time + proved set
import os,sys,re,subprocess,time,glob,json
tag=sys.argv[1]; root='/home/user/manyan'
os.makedirs(f'/tmp/w/tp/{tag}',exist_ok=True)
res={}
for l in sorted(glob.glob(root+'/tests/prove/*.lean')):
    m=os.path.basename(l)[:-5]
    if m.endswith('.check') or m=='premise' or not os.path.exists(f'{root}/tests/prove/{m}.tla'): continue
    txt=open(l).read()
    if re.search(r'^\\\* rejects:',open(f'{root}/tests/prove/{m}.tla').read(),re.M): continue
    ns=re.search(r'^namespace (\S+)',txt,re.M); ns=ns.group(1)+'.' if ns else ''
    names=re.findall(r'^theorem ([^\s]+_(?:holds|spec|toLtl))\b',txt,re.M)
    src=f'/tmp/w/tp/{tag}/{m}.lean'
    open(src,'w').write(txt+''.join(f'\n#print axioms {ns}{n}' for n in names)+'\n')
    t=time.time()
    p=subprocess.run(['lean','-M','8192',src],capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=root+'/.lake/build/lib/lean'))
    dt=time.time()-t
    out=p.stdout+p.stderr
    proved=sorted(set(n for n,a in re.findall(r"'(?:\S+\.)?(\S+)' depends on axioms: \[(.*)\]",out) if set(a.split(', '))<={'propext','Classical.choice','Quot.sound'}))
    res[m]={'t':round(dt,1),'exit':p.returncode,'proved':proved,'errors':out.count('error')}
    print(m,res[m]['t'],len(proved),res[m]['errors'],flush=True)
json.dump(res,open(f'/tmp/w/tp/{tag}.json','w'))
print('TOTAL',round(sum(r['t'] for r in res.values()),1))
