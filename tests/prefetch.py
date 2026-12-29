"""The fingerprint set's prefetches are in the build (#1621).

usage: prefetch.py ./manyan

gcc dropped every call of fp_prefetch once it no longer inlined it, and 0.38.0
waited for a cache miss on each new state. No output shows that, so this looks
for the instructions. It reads an ELF executable that links libc as a shared
library, whose code is then Manyan's alone; another kind it cannot judge."""
import re
import shutil
import subprocess
import sys


def main(binary):
    objdump = shutil.which("objdump")
    with open(binary, "rb") as f:
        elf = f.read(4) == b"\x7fELF"
    headers = subprocess.run([objdump, "-p", binary], capture_output=True, text=True).stdout if elf and objdump else ""
    if "NEEDED" not in headers:
        print("prefetch                   not checked: needs objdump and a dynamically linked ELF")
        return 0
    code = subprocess.run([objdump, "-d", "--no-show-raw-insn", binary], capture_output=True, text=True, check=True).stdout
    found = len(re.findall(r"\t(?:prefetch\w*|prfm)\b", code))
    print(f"prefetch                   {found} instructions")
    return 0 if found else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
