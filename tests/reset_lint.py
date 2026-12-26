"""Every file-scope mutable global of manyan.c is reset between checks, or
listed here as kept (#502): one left over from a check before fails only
where a process checks twice.

usage: reset_lint.py manyan.o, compiled without optimization or PIC
"""
import re
import subprocess
import sys
from pathlib import Path

# The functions that put the globals back to their start.
RESETS = ("reset_check", "layout_reset", "free_check", "dist_stop", "jit_abandon")

KEPT = {
    "tables, never written": "builtin_names cfg_keywords keywords sany_builtins symbols unicode_symbols "
        "at_def computed_each_time fast_act_none fast_none fast_rec_none in_builtins builtins_module",
    "the caller's, given before the check": "cur_ir defined ndefined library nlibrary quit result_file main_result "
        "explore_expr explore_exprs nexplore_exprs explore_invs nexplore_invs explored explored_json exploring loading",
    "the executable's command line, which checks once": "vacuity ir_roundtrip jit_on jit_after mcp_out mcp_self tl_tmp",
    "the signal handling of -backend, tlasm and -join, which only the executable runs": "bk_child scratch_clean join_dir",
    "-coordinator and -join, which only the executable runs": "dist_argc cappart_unclean dist_host links nlinks part_direct part_listener self_part part_whole whole_cap whole_map whole_n part_budget npart_unclean part_adds part_at part_cap part_full part_left part_max "
        "part_n part_nadds part_next part_next_fps part_now part_peer part_printed part_set part_states "
        "part_unclean partitions dist_argv dist_port dist_remote dist_workers "
        "dist_fd dist_batches dist_count dist_new dist_counts dist_found dist_known dist_sent dist_order ndist_order "
        "capdist_order",
    "set anew by each use before it is read": "assume_arena bk_made bk_nmade cp_s1 cp_s2 dump_redo forked graph_seen "
        "jit_built njit_built capjit_built jit_gn njit_gn capjit_gn jit_index jit_index_cap ly_fail_kind ly_fail_line "
        "ly_real_emit psearch_shared sym_replay_status",
    "put back by what set them, however the check ends": "limit_hit limited nrun_files run_path peers",
}


def mutable(obj):
    """The names of the globals obj keeps in a writable section."""
    out = subprocess.run(["objdump", "-t", obj], capture_output=True, text=True, check=True).stdout
    found = re.findall(r"\s(?:\.t?bss|\.t?data(?:\.rel(?:\.local)?)?|__DATA,__(?:bss|data|common|thread_\w+)|\*COM\*)"
                       r"\s+(?:\S+\s+)?(\S+)$", out, re.M)
    if sys.platform == "darwin":
        found = [name.removeprefix("_") for name in found]
    return {name for name in found if "." not in name and not re.match(r"ltmp\d+$", name)}   # not a section, a function's static or a label


def reset(source):
    """The globals the functions of RESETS clear or assign."""
    bodies = "".join(body for name in RESETS
                     for body in re.findall(rf"^static void {name}\(void\) \{{\n(.*?)^\}}", source, re.M | re.S))
    bodies = re.sub(r"/\*.*?\*/", "", bodies, flags=re.S)
    return set(re.findall(r"\bL?Z\((\w+)\)", bodies)) | \
        set(re.findall(r"\b([A-Za-z_]\w*)(?:\.\w+)*(?:\[[^\]]*\])? = ", bodies))


def main():
    source = (Path(__file__).resolve().parent.parent / "manyan.c").read_text()
    kept = set(" ".join(KEPT.values()).split())
    left = sorted(mutable(sys.argv[1]) - reset(source) - kept)
    gone = sorted(name for name in kept if not re.search(rf"\b{name}\b", source))
    for name in left:
        print(f"manyan.c: {name} is not reset: add it to reset_check, or to KEPT in tests/reset_lint.py")
    for name in gone:
        print(f"tests/reset_lint.py: {name} is kept, but manyan.c has no such name")
    return 1 if left or gone else 0


if __name__ == "__main__":
    sys.exit(main())
