"""hold.py DIR: lock DIR as the format's F21 says, print "held", and keep the lock until stdin ends."""
import fcntl, os, sys
fd = os.open(sys.argv[1], os.O_RDONLY)
fcntl.flock(fd, fcntl.LOCK_EX)
print("held", flush=True)
sys.stdin.read()
