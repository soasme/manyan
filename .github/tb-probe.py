# Inserts, before each top-level declaration of a Lean file, an #eval that
# prints the line, the clock and the process's peak and current memory.
import re, sys
src = open(sys.argv[1]).read().split("\n")
probe = ('#eval show IO Unit from do\n'
         '  let s ← IO.FS.readFile "/proc/self/status"\n'
         '  let l := (s.splitOn "\\n").filter fun x => x.startsWith "VmHWM" || x.startsWith "VmRSS"\n'
         '  IO.println s!"PROBE {LINE} {← IO.monoMsNow} {l}"\n')
start = re.compile(r'^(/--|theorem|def|noncomputable def|instance|abbrev|@\[)')
out, in_ns = [], False
for i, line in enumerate(src, 1):
    if i > 1 and src[i - 2] == "" and start.match(line):
        out.append(probe.replace("{LINE}", str(i)))
    out.append(line)
open(sys.argv[2], "w").write("\n".join(out))
