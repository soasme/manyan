"""rss.py FILE CMD...: run CMD, write its peak resident memory in MB to FILE, exit as it does."""
import resource, subprocess, sys
code = subprocess.call(sys.argv[2:])
open(sys.argv[1], "w").write(str(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024))
sys.exit(code)
