#!/usr/bin/env python3
import sys,os,subprocess,time,resource
# run.py CAP OUT ERR cmd...
cap=int(sys.argv[1]); out=sys.argv[2]; err=sys.argv[3]; cmd=sys.argv[4:]
t=time.time()
with open(out,'w') as o, open(err,'w') as e:
    p=subprocess.Popen(cmd,stdout=o,stderr=e,start_new_session=True)
    import threading
    fired=[]
    def kill():
        fired.append(1)
        try: os.killpg(p.pid,9)
        except Exception: pass
    tm=threading.Timer(cap,kill); tm.start()
    _,st,ru=os.wait4(p.pid,0); tm.cancel()
code='timeout' if fired else os.waitstatus_to_exitcode(st)
print(f"exit={code} wall={time.time()-t:.1f} maxrss_mb={ru.ru_maxrss//1024}")
