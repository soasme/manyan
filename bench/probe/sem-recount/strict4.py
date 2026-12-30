import subprocess,re,sys
S='.lake/build/bin/manyan-sem'
cur=None; out=[]
for l in open('tests/ref/proofs.out',encoding='utf8').read().split('\n'):
    if re.fullmatch(r'[A-Za-z0-9_/]+',l): cur=l; continue
    if 'not proved' in l: out.append((cur,l))
models={}
def model(m):
    if m not in models:
        models[m]=subprocess.run([S,'model','tests/ref/'+m+'.tla','tests/ref/'+m+'.cfg'],capture_output=True,text=True).stdout.split('\n')
    return models[m]
textual_open=re.compile(r'model says unknown|cuts its search short|answers no more')
n_textual_def=0; strict_open=[]
for m,l in out:
    if textual_open.search(l): continue
    n_textual_def+=1
    mo=model(m); name=re.match(r'(invariant|property) (\S+)',l)
    first=next((x for x in mo if x and not re.match(r'(states|init|depth) ',x)),'')
    if first.startswith(('unknown','undefined','error','cut')): strict_open.append((m,l[:70],'module: '+first[:40])); continue
    if name:
        row=[x for x in mo if x.startswith(name.group(1)+' '+name.group(2)+' ')]
        if row and 'unknown' in row[0]: strict_open.append((m,l[:70],row[0][:60]))
print('textual definite not-proved',n_textual_def,'of which model-open',len(strict_open))
for s in strict_open: print(s)
