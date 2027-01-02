"""measure.py LABEL CMD... : run CMD, print "LABEL rc=N wall=S peak_rss_mb=M" (peak of the summed RSS of the process tree)."""
import os, subprocess, sys, time

def tree_rss_kb():
    ppid, rss = {}, {}
    for p in os.listdir('/proc'):
        if not p.isdigit():
            continue
        try:
            st = open(f'/proc/{p}/stat').read().rsplit(')', 1)[1].split()
            ppid[int(p)] = int(st[1])
            rss[int(p)] = int(st[21]) * 4
        except OSError:
            pass
    return ppid, rss

label, cmd = sys.argv[1], sys.argv[2:]
t0 = time.time()
proc = subprocess.Popen(cmd, start_new_session=True)
peak = 0
while proc.poll() is None:
    ppid, rss = tree_rss_kb()
    live, frontier = {proc.pid}, {proc.pid}
    while frontier:
        frontier = {c for c, p in ppid.items() if p in frontier and c not in live}
        live |= frontier
    peak = max(peak, sum(rss[p] for p in live if p in rss))
    time.sleep(0.2)
print(f'{label} rc={proc.returncode} wall={time.time() - t0:.1f}s peak_rss_mb={peak // 1024}', flush=True)
