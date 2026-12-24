"""Run against this repository's own Python package and library, as python/test_manyan.py does.

`make test-pyspec` sets MANYAN_LIB (libmanyan.so or .dylib) and MANYAN (the executable).
"""

import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(HERE), str(ROOT / "python")]

import manyan  # noqa: E402

setattr(manyan, "find_manyan_lib", lambda: os.environ["MANYAN_LIB"])
setattr(manyan, "find_manyan_bin", lambda: os.environ.get("MANYAN", str(ROOT / "manyan")))
