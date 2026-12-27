"""python -m manyan runs the executable, as manyan on the PATH does; the
-backend commands it does itself, with no curl or tar (manyan.backend)."""
import os
import subprocess
import sys

from manyan import find_manyan_bin


def main():
    if sys.platform != "win32" and sys.argv[1:] and sys.argv[1].startswith("-backend"):
        from manyan import backend
        status = backend.command(sys.argv[1:])
        if status is not None:
            sys.exit(status)
    manyan = find_manyan_bin()
    if sys.platform == "win32":
        sys.exit(subprocess.call([manyan, *sys.argv[1:]]))
    os.execv(manyan, [manyan, *sys.argv[1:]])


if __name__ == "__main__":
    main()
