"""Every mutable global of manyan.c is reset between checks, or listed here
as kept (#502): one left over from a check before fails only where a process
checks twice. A function's static is one too (#1268): reset_check cannot name
it, so it is moved to file scope and reset there, or listed as function.name.

usage: reset_lint.py manyan.o, compiled without optimization or PIC
       reset_lint.py --self-test CC
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

# The functions that put the globals back to their start.
RESETS = ("reset_check", "layout_reset", "free_check", "dist_stop", "jit_abandon")

KEPT = {
    "tables, never written": "builtin_names cfg_keywords keywords sany_builtins symbols unicode_symbols "
        "ly_api at_def computed_each_time fast_act_none fast_none fast_rec_none in_builtins builtins_module",
    "the caller's, given before the check": "cur_ir defined ndefined library nlibrary quit validate_report "
        "explore_expr explore_exprs nexplore_exprs explore_invs nexplore_invs explored explored_json exploring loading",
    "the executable's command line, which checks once": "fp_width fp_stop vacuity ir_roundtrip jit_on jit_check jit_after",
    "the signal handling of -backend, tlasm and -join, which only the executable runs": "bk_child scratch_clean join_dir",
    "-coordinator and -join, which only the executable runs": "dist_argc dist_refused_at dist_said dist_stderr cappart_unclean dist_host links nlinks part_direct part_listener self_part part_whole whole_cap whole_map whole_n part_budget npart_unclean part_adds part_at part_cap part_full part_left part_max "
        "part_n part_nadds part_next part_next_fps part_now part_peer part_printed part_set part_states part_warnings "
        "part_unclean partitions dist_argv dist_port dist_remote dist_workers "
        "dist_fd dist_batches dist_spare dist_plain dist_count dist_new dist_counts dist_found dist_known dist_sent dist_order ndist_order "
        "capdist_order part_alive.said part_turn.order part_turn.cap part_expand.one part_expand.printed part_expand.warnings part_expand.unclean "
        "part_expand.succs part_behavior.chain part_behavior.kept part_behavior.cap part_behavior.found link_poll.fds",
    "set anew by each use before it is read": "assume_arena cp_s1 cp_s2 dump_redo forked graph_seen "
        "jit_built njit_built capjit_built jit_gn njit_gn capjit_gn jit_index jit_index_cap ly_fail_kind ly_fail_line "
        "ly_real_emit psearch_shared sym_replay_status ly_comp_wait",
    "a build abandoned by reset_check, with its code": "ly_build",
    "put back by what set them, however the check ends": "cancel_state memory_default limit_hit interrupted hushed limited limit_running nrun_files run_path peers call_primes.depth ly_probing",
    # functions' statics, as function.name
    "rewritten by each call before it is read": "manyan_error_at.module dist_poll.fds",
    "zeros, only read": "sim_alone.none sim_alone.first",
    "once for the process, which is its meaning": "jit_compile.registered ly_compile.registered",
    "of -backend, tlasm and -coordinator, which only the executable runs": "dist_poll.deaf",
}


def mutable(obj):
    """The names of the globals obj keeps in a writable section, and those of
    its functions' statics, which gcc calls name.N and clang function.name."""
    out = subprocess.run(["objdump", "-t", obj], capture_output=True, text=True, check=True).stdout
    found = re.findall(r"\s(?:\.t?bss|\.t?data(?:\.rel(?:\.local)?)?|__DATA,__(?:bss|data|common|thread_\w+)|\*COM\*)"
                       r"\s+(?:\S+\s+)?(\S+)$", out, re.M)
    if sys.platform == "darwin":   # C's names start with _ there; a label, as l_constinit, does not
        found = [name[1:] for name in found if name.startswith("_")]
    plain, statics = set(), set()
    for name in found:
        if re.match(r"(ltmp\d+|l_constinit)\b", name) or name.startswith("."):   # a label, a section
            continue
        name = name.split("$")[0]   # thread-local storage's companions
        parts = name.split(".")
        if len(parts) == 1:
            plain.add(name)
        else:
            statics.add(parts[-2] if parts[-1].isdigit() else parts[-1])
    return plain, statics


def uncommented(source):
    """source without its comments, and with its string and character
    literals emptied."""
    return re.sub(r"""/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'""",
                  lambda m: m[0][0] * 2 if m[0][0] in "\"'" else " ", source, flags=re.S)


def declared(text):
    """The names a declaration declares that can be written, given what
    follows its "static": not those of a const type, or a const pointer."""
    depth, flat = 0, []
    for c in text:
        if c in "{[(":
            depth += 1
        elif c in "}])":
            depth -= 1
        elif not depth:
            if c == ";":
                break
            flat.append(c)
    names, const = [], False
    for i, part in enumerate("".join(flat).split(",")):
        part = part.split("=")[0]
        words = re.findall(r"[A-Za-z_]\w*", part)
        if i == 0:
            const = "const" in words
        star = part.rfind("*")
        read_only = const if star < 0 else "const" in re.findall(r"\w+", part[star:])
        if words and not read_only:
            names.append(words[-1])
    return names


def local_statics(source):
    """(function, name) of each static declared inside a function."""
    source = uncommented(source)
    heads = [(m.start(), m[1] or m[2]) for m in
             re.finditer(r"^(?:[A-Z_0-9]+\((\w+)[^\n]*\{|(?!typedef\b)[A-Za-z_][\w \t*]*?\b(\w+)\()", source, re.M)]
    found, at = set(), 0
    function = None
    for m in re.finditer(r"(?:^[ \t]+|[{;][ \t]*)static\b", source, re.M):
        while at < len(heads) and heads[at][0] < m.start():
            function = heads[at][1]
            at += 1
        found.update((function, name) for name in declared(source[m.end():m.end() + 4000]))
    return found


def reset(source):
    """The globals the functions of RESETS clear or assign."""
    bodies = "".join(body for name in RESETS
                     for body in re.findall(rf"^static void {name}\(void\) \{{\n(.*?)^\}}", source, re.M | re.S))
    bodies = re.sub(r"/\*.*?\*/", "", bodies, flags=re.S)
    return set(re.findall(r"\bL?Z\((\w+)\)", bodies)) | \
        set(re.findall(r"\b([A-Za-z_]\w*)(?:\.\w+)*(?:\[[^\]]*\])? = ", bodies))


def complaints(obj, source, kept):
    """What is wrong with obj, compiled from source, when kept names what is
    not reset."""
    plain, statics = mutable(obj)
    local = local_statics(source)
    out = [f"{name} is not reset: add it to reset_check, or to KEPT in tests/reset_lint.py"
           for name in sorted(plain - reset(source) - kept)]
    for name in sorted(statics):
        keys = sorted(f"{function}.{n}" for function, n in local if n == name) or [name]
        out += [f"{key} is a function's static, never reset: move it to file scope and reset it in reset_check, "
                "or add it to KEPT in tests/reset_lint.py" for key in keys if key not in kept]
    return out


def self_test(cc):
    """A planted static fails; reset at file scope, or listed, it passes; a
    constant table needs neither."""
    reset_check = "static void reset_check(void) {\n%s}\n"
    body = "const char *f(int i) {\n    static const char *const table[] = {\"a\", \"b\"};\n%s    return table[i] + n++;\n}\n"
    planted = body % "    static int n;\n" + reset_check % ""
    moved = "static int n;\n" + body % "" + reset_check % "    n = 0;\n"
    with tempfile.TemporaryDirectory() as tmp:
        def run(source, kept=frozenset()):
            c, o = Path(tmp, "t.c"), Path(tmp, "t.o")
            c.write_text(source)
            subprocess.run([*cc.split(), "-O0", "-fno-pic", "-w", "-c", str(c), "-o", str(o)], check=True)
            return complaints(str(o), source, set(kept))
        got = run(planted), run(planted, {"f.n"}), run(moved)
    if len(got[0]) == 1 and got[0][0].startswith("f.n is") and not got[1] and not got[2]:
        return 0
    print(f"tests/reset_lint.py --self-test: {got}")
    return 1


def main():
    if sys.argv[1] == "--self-test":
        return self_test(sys.argv[2])
    source = (Path(__file__).resolve().parent.parent / "manyan.c").read_text()
    kept = set(" ".join(KEPT.values()).split())
    local = {f"{function}.{name}" for function, name in local_statics(source)}
    left = complaints(sys.argv[1], source, kept)
    gone = sorted(name for name in kept
                  if not (name in local if "." in name else re.search(rf"\b{name}\b", source)))
    for complaint in left:
        print(f"manyan.c: {complaint}")
    for name in gone:
        print(f"tests/reset_lint.py: {name} is kept, but manyan.c has no such name")
    return 1 if left or gone else 0


if __name__ == "__main__":
    sys.exit(main())
