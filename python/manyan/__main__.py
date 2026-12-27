"""python -m manyan runs the executable, as manyan on the PATH does, but for
tlasm's commands and -backend-install, which the package does itself, with no
git, curl or tar."""
import os
import subprocess
import sys

from manyan import find_manyan_bin


def main():
    command = sys.argv[1] if len(sys.argv) > 1 else ""
    if command in ("-add", "-remove", "-lock", "-sync"):
        from manyan import tlasm
        sys.exit(tlasm.main())
    if command == "-backend-install":
        from manyan import backends
        sys.exit(backends.main())
    manyan = find_manyan_bin()
    if sys.platform == "win32":
        sys.exit(subprocess.call([manyan, *sys.argv[1:]]))
    os.execv(manyan, [manyan, *sys.argv[1:]])


if __name__ == "__main__":
    main()
