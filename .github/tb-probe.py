# tb-probe.py IN OUT: adds experiments for #178, then before each top-level
# declaration an #eval that prints the line, the clock and the process's
# peak and current memory since the last probe (it resets the peak).
import re, sys
src = open(sys.argv[1]).read().split("\n")
after = {  # a line starting with the key is followed by the experiments
  "theorem D_nodup": ['#eval stateOkR? D.reverse (.name "Inv")',
                      'theorem t_selfD : sameDefs? D D = true := by decide +kernel',
                      'theorem t_selfFm : sameDefs? fm.defs fm.defs = true := by decide +kernel'],
  "theorem I0_enabled": ['#eval ((hideLocals F0).defs.all fun q => q.2.2.enabledActs.isEmpty)',
                         '#eval ((hideLocals F0).vars.all fun x => instKept I0 x)'],
}
probe = ('#eval show IO Unit from do\n'
         '  let s ← IO.FS.readFile "/proc/self/status"\n'
         '  let l := (s.splitOn "\\n").filter fun x => x.startsWith "VmHWM" || x.startsWith "VmRSS"\n'
         '  IO.println s!"PROBE {LINE} {← IO.monoMsNow} {l}"\n'
         '  try IO.FS.writeFile "/proc/self/clear_refs" "5" catch e => IO.println s!"clear_refs {e}"\n')
start = re.compile(r'^(theorem|def|noncomputable def|instance|abbrev)\b')
out, i, n = [], 0, len(src)
while i < n:
    line = src[i]
    if start.match(line):
        # up over its docstring
        j = len(out)
        if j and out[-1].rstrip().endswith("-/"):
            k = j - 1
            while k >= 0 and not out[k].startswith("/--"): k -= 1
            if k >= 0: j = k
        out.insert(j, probe.replace("{LINE}", str(i + 1)))
        if line.startswith("theorem thm8_spec"): out.insert(j + 1, "set_option maxRecDepth 8192 in")
    out.append(line)
    for key, add in after.items():
        if line.startswith(key):
            # to the end of a one-line theorem
            while out[-1].rstrip().endswith(":=") or (i + 1 < n and src[i + 1].startswith("  ")):
                i += 1; out.append(src[i])
            out += add
    i += 1
open(sys.argv[2], "w").write("\n".join(out))
