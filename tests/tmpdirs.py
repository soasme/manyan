"""One directory for a test run's temporary files (#1744).

Importing this makes manyan-test-PID-* under the system's temporary directory
and has tempfile make everything in it, TLC's -metadir included. It is removed
when the run ends, or is stopped by SIGINT, SIGTERM or SIGHUP; what a run
killed outright left, the next run removes. The environment's TMPDIR, which
the programs under test see, is not changed.
"""
import atexit
import glob
import os
import shutil
import signal
import tempfile

PREFIX = "manyan-test-"


def sweep(root):
    """Removes the directories of runs that are no longer running."""
    if os.name == "nt":   # os.kill there ends a process, whatever the signal
        return
    for left in glob.glob(os.path.join(glob.escape(root), PREFIX + "*-*")):
        try:
            os.kill(int(os.path.basename(left)[len(PREFIX):].split("-")[0]), 0)
        except ProcessLookupError:
            shutil.rmtree(left, ignore_errors=True)
        except (ValueError, OSError):   # not ours, or another user's
            pass


def use():
    root = tempfile.gettempdir()
    sweep(root)
    top = tempfile.mkdtemp(prefix=f"{PREFIX}{os.getpid()}-", dir=root)
    tempfile.tempdir = top
    owner = os.getpid()

    def remove():
        if os.getpid() == owner:   # not in a forked child
            shutil.rmtree(top, ignore_errors=True)

    def stopped(number, frame):
        remove()
        signal.signal(number, signal.SIG_DFL)
        os.kill(os.getpid(), number)

    atexit.register(remove)
    for name in ("SIGINT", "SIGTERM", "SIGHUP"):
        number = getattr(signal, name, None)
        if number is not None and signal.getsignal(number) in (signal.SIG_DFL, signal.default_int_handler):
            signal.signal(number, stopped)


use()
