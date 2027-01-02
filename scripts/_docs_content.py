"""Documentation pages of the Manyan site.

The Get Started pages are written here; the rest are sections of docs/*.md,
so the site and the markdown on GitHub never drift apart.
"""

from __future__ import annotations

import html
import posixpath
import re
from pathlib import Path

import markdown

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
REPO = "https://github.com/soasme/manyan"


def _code(lang: str, source: str, *, title: str = "") -> str:
    """Emit a fenced code placeholder rendered with syntax highlighting and Copy button."""
    attrs = f' data-lang="{html.escape(lang)}"'
    if title:
        attrs += f' data-title="{html.escape(title)}"'
    return f'<pre class="code-block"{attrs}><code>{html.escape(source.strip())}</code></pre>'


def _admonition(kind: str, title: str, body_html: str) -> str:
    return (
        f'<div class="admonition {kind}">'
        f'<div class="admonition-title">{html.escape(title)}</div>'
        f'<div class="admonition-body">{body_html}</div>'
        f"</div>"
    )


# ---------------------------------------------------------------------------
# Pages read from docs/*.md: (slug, title, section, tab, description, file, heading).
# A heading takes that ## section of the file; None takes the whole file.

MD_PAGES = [
    ("manual/building", "Building", "Start", "start",
     "Build Manyan from source with a C11 compiler, profile-guided; install it, or use the PyPI and npm packages.",
     "manual.md", "Building"),
    ("manual/running", "Running", "Check specs", "check",
     "Manyan's command line: every option, the files it reads, and what it prints.",
     "manual.md", "Running"),
    ("manual/packages", "Packages: tlasm", "Checkers and packages", "tools",
     "tlasm takes TLA⁺ modules from git repositories, at their tags, into a project's tlasm_modules/, with manyan -add, -remove, -lock and -sync.",
     "manual.md", "Packages: tlasm"),
    ("manual/backends", "Other Checkers: -backend", "Checkers and packages", "tools",
     "manyan -backend runs TLC, Apalache, tlc-rs and other checkers with Manyan's options, installed and pinned per project, as rustup and uv do.",
     "backends.md", None),
    ("manual/configuration", "Model Configuration", "Check specs", "check",
     "The model configuration file: CONSTANT, INIT and NEXT or SPECIFICATION, INVARIANT, PROPERTY, SYMMETRY, VIEW and the rest.",
     "manual.md", "Model configuration"),
    ("manual/checks", "What Is Checked", "Check specs", "check",
     "Assumptions, invariants, action properties, deadlock and temporal properties under fairness, as TLC checks them.",
     "manual.md", "What is checked"),
    ("manual/vacuity", "Vacuity", "Check specs", "check",
     "-vacuity warns, after a check that finds no error, of what may have passed for want of anything to check.",
     "manual.md", "Vacuity: -vacuity"),
    ("manual/trace-validation", "Trace Validation", "Check specs", "check",
     "-validateTrace checks that a spec has a behavior whose states are a trace's, as for the logs of MongoDB, Azure CCF and etcd/raft.",
     "manual.md", "Trace validation"),
    ("manual/mbt", "Model-Based Testing", "Check specs", "check",
     "Generate tests of a system from its spec: Python's manyan.mbt steps a spec in the process.",
     "manual.md", "Model-based testing"),
    ("manual/mcp", "MCP Server", "Python and embedding", "python",
     "manyan -mcp serves the Model Context Protocol, for an agent to check, simulate and explore specs.",
     "manual.md", "MCP"),
    ("manual/simulation", "Simulation", "Check specs", "check",
     "Random simulation with -simulate and -generate, drawing the same behaviors as TLC for a seed.",
     "manual.md", "Simulation"),
    ("manual/lint-fmt", "Linting and Formatting", "Check specs", "check",
     "-lint checks a module as SANY does; -fmt writes it in one layout.",
     "lint-fmt.md", None),
    ("manual/symbolic", "Symbolic Checking", "Check specs", "check",
     "Experimental: -symbolic checks bounded behaviors with a SAT solver, as Apalache does.",
     "manual.md", "Symbolic checking (experimental)"),
    ("manual/typecheck", "Type Checking", "Check specs", "check",
     "Experimental: -typecheck checks types and @type annotations as Apalache's type checker does.",
     "manual.md", "Type checking (experimental)"),
    ("manual/exit-statuses", "Exit Statuses", "Check specs", "check",
     "Manyan's exit statuses, the same as TLC's, so scripts and CI written for TLC run it unchanged.",
     "manual.md", "Exit statuses"),
    ("manual/limits", "Limits", "Check specs", "check",
     "-timeout and -memory end a check that would take more, with its counts so far and exit status 124 or 125.",
     "manual.md", "Limits"),
    ("manual/workers", "Workers", "Check specs", "check",
     "Parallel checking with -workers: deterministic, with the same violation and trace for any number of workers.",
     "manual.md", "Workers"),
    ("manual/distributed", "Workers on Other Machines", "Check specs", "check",
     "As TLC's distributed mode: -coordinator and -join expand a check's states on other machines.",
     "manual.md", "Workers on other machines"),
    ("python", "Python", "Python and embedding", "python",
     "pip install manyan: run a check, check in Python's process, and test a system against its spec with manyan.mbt.",
     "../python/README.md", None),
    ("python/pyspec", "pyspec: Specs in Python Syntax", "Python and embedding", "python",
     "Experimental: a spec language with Python's syntax and TLA+'s meaning, run from a checkout.",
     "../examples/pyspec/README.md", None),
    ("javascript", "JavaScript", "Python and embedding", "python",
     "@soasme/manyan: Manyan compiled to WebAssembly, for a web page or Node.js.",
     "../javascript/README.md", None),
    ("rust", "Rust", "Python and embedding", "python",
     "The manyan crate: check a specification in process and get what it found as Rust values.",
     "../crates/manyan/README.md", None),
    ("manual/library", "C Library", "Python and embedding", "python",
     "Embed Manyan with its C API: check a spec in process and define native operators.",
     "manual.md", "Library"),
    ("manual/testing", "Testing", "Internals", "reference",
     "How Manyan is tested against TLC and Apalache: conformance suites, fuzzing, and reference semantics.",
     "manual.md", "Testing"),
    ("manual/hidden-variables", "Hidden Variables: \\EE", "Check specs", "check",
     "-strict checks \\EE h : F for a safety F over a small finite domain of the hidden variable.",
     "manual.md", "Hidden variables: \\EE"),
    ("manual/machine-closure", "Machine Closure: -strict -lint", "Check specs", "check",
     "-strict -lint warns where a specification may not be machine closed: a fairness condition that adds safety.",
     "manual.md", "Machine closure: -strict -lint"),
    ("manual/strict", "TLA⁺ or TLC: -strict", "Check specs", "check",
     "By default Manyan answers as TLC; with -strict, as TLA⁺ and manyan-sem do: what it is, how it works, and a table of each difference.",
     "strict.md", None),
    ("manual/limitations", "Limitations", "Check specs", "check",
     "What Manyan leaves out of TLC by decision, and why.",
     "manual.md", "Limitations"),
    ("reference/standard", "The Manyan TLA⁺ Standard", "Reference", "reference",
     "The language Manyan accepts and the results it must produce: what a specification means, with manyan-sem deciding and TLC 1.8.0 a cross-check.",
     "standards/tla2.md", None),
    ("reference/output", "The Manyan Output Specification", "Reference", "reference",
     "What Manyan prints for each outcome of each mode, and its exit statuses: TLC's output at first, changed only by a new version.",
     "standards/output.md", None),
    ("reference/types", "The Manyan Type Annotation Standard", "Reference", "reference",
     "What @type and @typeAlias comments say, where they go, the type of every operator, and which modules -typecheck accepts.",
     "standards/types.md", None),
    ("reference/std", "Standard Modules", "Reference", "reference",
     "The operators of TLC's standard modules and CommunityModules that Manyan computes in C, and how to write one.",
     "std.md", None),
    ("proofs/prove", "manyan-sem prove", "Semantics and proofs", "proofs",
     "Experimental: write a TLA+ module's theorems and proofs as Lean, and check them.",
     "prove.md", None),
    ("reference/manyanlib", "Manyanlib: the Lean Library", "Semantics and proofs", "proofs",
     "TLA⁺'s semantics as a Lean 4 library: evaluate expressions, check models as TLC does, and the theorems behind the answers.",
     "manyanlib.md", None),
    ("reference/tlasm", "The tlasm Standard", "Checkers and packages", "tools",
     "tlasm, the TLA⁺ spec manager: tlasm.json, tlasm.lock, how versions resolve, and the tlasm_modules directory, for any tool to implement.",
     "tlasm.md", None),
    ("reference/ee-design", "\\EE under -strict: Design", "Internals", "reference",
     "How -strict checks \\EE h : F: the search over a state and the set of values h may have, and its cost.",
     "ee-design.md", None),
    ("reference/frontend", "Writing a Frontend for Manyan", "Python and embedding", "python",
     "Build a model in memory through manyan.h's IR, from C, Rust, Python or JavaScript, and check it with no TLA⁺ text.",
     "frontend.md", None),
    ("internals/layout", "Fixed Layouts", "Internals", "reference",
     "A design for checking a spec on fixed-size, packed states, and where it stands.",
     "layout.md", None),
    ("internals/pairs", "Pair Coverage", "Internals", "reference",
     "tests/pairs: small specifications that combine two features, run in TLC and in Manyan.",
     "pairs.md", None),
    ("reference/specular", "Specular Findings", "Internals", "reference",
     "Every bug Specular, an AI agent that models the code in TLA⁺, has found in Manyan: its issue, fix, release and models.",
     "specular.md", None),
    ("reference/manyan-sem", "manyan-sem: Checking a Checker", "Semantics and proofs", "proofs",
     "manyan-sem, the reference semantics as a program, checks any model checker's counterexamples against TLA⁺.",
     "reference.md", None),
    ("benchmarks", "Benchmark", "Internals", "reference",
     "Manyan against TLC on the bench specs, with 1 worker and with 4: wall-clock seconds and speedups.",
     "benchmark.md", None),
    ("benchmarks/full", "Full Benchmark", "Internals", "reference",
     "Manyan against TLC on the models of tlaplus/Examples: does it print what TLC prints on specs it was not written for?",
     "fullbench.md", None),
    ("benchmarks/symbolic", "Symbolic Benchmark", "Internals", "reference",
     "-symbolic against Apalache on the models of tlaplus/Examples that Apalache checks.",
     "symbolic-bench.md", None),
    ("benchmarks/etcd", "etcd Trace Validation", "Internals", "reference",
     "etcd's raft trace validation, run with Manyan and with TLC.",
     "etcd.md", None),
    ("benchmarks/optimizations", "Optimizations", "Internals", "reference",
     "What made Manyan fast, what was tried and gave nothing, and how to measure.",
     "optimizations.md", None),
    ("benchmarks/apalache-gaps", "Apalache Gaps", "Check specs", "check",
     "What -symbolic does not yet do that Apalache 0.63.0 does, measured on Apalache's own tests.",
     "apalache-gaps.md", None),
    ("users", "Who Uses Manyan", "Project", "start",
     "Projects that run Manyan: Specular, tla-py and FuzzTLA, and how each uses it.",
     "users.md", None),
    ("roadmap", "Roadmap", "Project", "start",
     "Where Manyan is going: the same as TLC, fast where TLC is slow, and embeddable.",
     "roadmap.md", None),
    ("changelog", "Changelog", "Project", "start",
     "Release history for Manyan.",
     "../CHANGELOG.md", None),
]

FENCE_RE = re.compile(r"^(```|~~~)")
HEAD_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*#*\s*$")
# A release in CHANGELOG.md, "2026-12-01 0.20.2:", is a ## heading
RELEASE_RE = re.compile(r"^(\d{4}-\d{2}-\d{2}) (\d[\w.]*):$")
# Anchors of docs/*.md sections that a page of another file now holds
LINK_ALIASES = {("manual.md", "tla-or-tlc--strict"): ("manual/strict", "")}
LANGS = {"sh": "bash", "shell": "bash", "console": "bash", "bash": "bash", "python": "python", "py": "python", "tla": "tla"}


def _anchor(text: str, seen: dict[str, int]) -> str:
    """GitHub's anchor of a heading: lowercase, punctuation dropped, spaces dashes."""
    plain = re.sub(r"[`*_]|\[([^\]]*)\]\([^)]*\)", r"\1", text)
    s = re.sub(r"[^\w\- ]", "", plain.lower()).replace(" ", "-")
    n = seen.get(s, 0)
    seen[s] = n + 1
    return f"{s}-{n}" if n else s


def _sections(name: str) -> list[tuple[str, str, list[str]]]:
    """docs/<name> as (heading, anchor, lines) per ## section, its text before the first as ("", "", lines).

    Each heading line in the lines carries its anchor as an explicit {#id}.
    """
    seen: dict[str, int] = {}
    sections: list[tuple[str, str, list[str]]] = [("", "", [])]
    fenced = False
    for line in (DOCS / name).read_text(encoding="utf-8").splitlines():
        line = RELEASE_RE.sub(r"## \2 (\1)", line)
        if FENCE_RE.match(line):
            fenced = not fenced
        m = None if fenced else HEAD_RE.match(line)
        if not m:
            sections[-1][2].append(line)
            continue
        level, text = len(m.group(1)), m.group(2)
        if level == 1:
            continue
        anchor = _anchor(text, seen)
        if level == 2:
            sections.append((text, anchor, []))
        else:
            sections[-1][2].append(f"{m.group(1)} {text} {{#{anchor}}}")
    return sections


def _link_map() -> dict[tuple[str, str], tuple[str, str]]:
    """(file, anchor) to (slug, anchor) for every heading the md pages show; (file, "") to the file's first page."""
    links: dict[tuple[str, str], tuple[str, str]] = {}
    for slug, _title, _sec, _tab, _desc, name, heading in MD_PAGES:
        links.setdefault((name, ""), (slug, ""))
        for text, anchor, lines in _sections(name):
            if heading is not None and text != heading:
                continue
            if anchor:
                links[(name, anchor)] = (slug, "" if heading else anchor)
            for line in lines:
                m = re.search(r"\{#([^}]+)\}$", line)
                if m and not FENCE_RE.match(line):
                    links[(name, m.group(1))] = (slug, m.group(1))
    links.update(LINK_ALIASES)
    return links


def _href(href: str, name: str, slug: str, links: dict[tuple[str, str], tuple[str, str]]) -> str:
    """A link in docs/<name>, on the page slug, as a link of the site."""
    if re.match(r"[a-z]+:", href):
        return href
    path, _, frag = href.partition("#")
    in_repo = posixpath.normpath(posixpath.join("docs", posixpath.dirname(name), path)) if path else ""
    target = posixpath.relpath(in_repo, "docs") if path else name
    if (target, frag) in links:
        to, anchor = links[(target, frag)]
        if to == slug and anchor:
            return f"#{anchor}"
        return f"{{ROOT}}{to}/" + (f"#{anchor}" if anchor else "")
    if not target.startswith("../") and (DOCS / target).is_file():
        return "{ROOT}" + target + (f"#{frag}" if frag else "")
    return f"{REPO}/blob/main/{in_repo}" + (f"#{frag}" if frag else "")


def _md_body(slug: str, name: str, heading: str | None, links: dict[tuple[str, str], tuple[str, str]]) -> str:
    parts = []
    for text, anchor, lines in _sections(name):
        if heading is None:
            if anchor:
                parts.append(f"## {text} {{#{anchor}}}")
            parts.extend(lines)
        elif text == heading:
            # The section's heading is the page's title: its subheadings go up a level.
            parts.extend(line[1:] if line.startswith("###") and "{#" in line else line for line in lines)
    body = markdown.markdown("\n".join(parts), extensions=["tables", "fenced_code", "attr_list"])

    def code(m: re.Match[str]) -> str:
        return f'<pre class="code-block" data-lang="{LANGS.get(m.group(1) or "", "text")}"><code>'

    body = re.sub(r'<pre><code(?: class="language-([\w+-]+)")?>', code, body)
    return re.sub(r'href="([^"]+)"', lambda m: f'href="{html.escape(_href(html.unescape(m.group(1)), name, slug, links))}"', body)


def _md_pages() -> dict[str, dict[str, object]]:
    links = _link_map()
    return {
        slug: {
            "section": section,
            "tab": tab,
            "slug": slug,
            "title": title,
            "description": desc,
            "keywords": f"{title} {name}",
            "body": _md_body(slug, name, heading, links),
        }
        for slug, title, section, tab, desc, name, heading in MD_PAGES
    }


# ---------------------------------------------------------------------------


def build_pages(version: str) -> list[dict[str, object]]:
    """Return all documentation pages grouped by section."""
    md = _md_pages()
    die_hard_tla = _code("tla", (ROOT / "examples" / "DieHard.tla").read_text(encoding="utf-8"), title="DieHard.tla")
    die_hard_cfg = _code("text", (ROOT / "examples" / "DieHard.cfg").read_text(encoding="utf-8"), title="DieHard.cfg")
    die_hard_run = _code(
        "bash",
        f"""$ manyan DieHard
manyan version {version}
Finished computing initial states: 1 distinct state generated.
Error: Invariant NotSolved is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ big = 0
/\\ small = 0

State 2: <Next line 9, col 12 to line 9, col 37 of module DieHard>
/\\ big = 5
/\\ small = 0

State 3: <Next line 13, col 44 to line 13, col 79 of module DieHard>
/\\ big = 2
/\\ small = 3

...

State 7: <Next line 13, col 44 to line 13, col 79 of module DieHard>
/\\ big = 4
/\\ small = 3

73 states generated, 14 distinct states found, 1 states left on queue.
The depth of the complete state graph search is 7.""",
    )
    return [
        # Start
        {
            "section": "Start",
            "tab": "start",
            "slug": "",
            "title": "Manyan",
            "description": "A TLA⁺ toolchain: a model checker compatible with TLC and Apalache, a checker manager, packages, a semantics and prover in Lean, and Python.",
            "keywords": "manyan tla+ model checker tlc apalache formal verification c11 wasm",
            "body": f"""
<p class="lead"><strong>A TLA⁺ toolchain with a fast model checker at its core, compatible with TLC and Apalache.</strong></p>

<ul class="plain-points">
  <li><strong>Check specs</strong> as TLC does, with TLC's output and exit statuses, without a JVM. With <code>-strict</code>, get TLA⁺'s answer where TLC's differs.</li>
  <li><strong>Run other checkers</strong> with <code>manyan -backend</code>: TLC, Apalache and others, pinned per project.</li>
  <li><strong>Share modules</strong> as packages with tlasm.</li>
  <li><strong>Prove</strong> with <code>manyan-sem</code>, a semantics of TLA⁺ in Lean 4.</li>
  <li><strong>Embed</strong> it from C, Python, Rust or JavaScript, or try it in the <a href="{{ROOT}}playground/">Playground</a>.</li>
</ul>

<h2 id="install">Installation</h2>
{_code("bash", '''curl -fsSL https://manyan.julin.ai/install.sh | sh   # the binary, to ~/.local/bin
pip install manyan            # or: uv tool install manyan
npx @soasme/manyan-cli DieHard  # the binary, through npm
npm install @soasme/manyan    # WebAssembly, for a web page or Node.js
cargo install manyan-cli      # the binary, through cargo
cargo add manyan              # Rust, in process''')}
<p><a href="{{ROOT}}get-started/install/">Installation</a> has the release binaries and the build from source. Manyan is before 1.0, so its commands and APIs can change.</p>

<h2 id="at-a-glance">A First Check</h2>
<p>Measure 4 gallons with a 3 gallon jug and a 5 gallon jug. The invariant <code>NotSolved</code> says it cannot be done, so its counterexample is a solution:</p>
{die_hard_tla}
{die_hard_cfg}
{die_hard_run}
<p>The exit status is <code>12</code>, an invariant is violated, as TLC's. So scripts and CI written for TLC run Manyan as they run TLC. The <a href="{{ROOT}}get-started/quickstart/">Quick Start</a> goes on from here.</p>

<h2 id="next-steps">Pick a Path</h2>
<span id="modes"></span>
<table>
  <thead><tr><th>To</th><th>Start at</th><th>Also</th></tr></thead>
  <tbody>
    <tr><td><strong>Check specs</strong></td><td><a href="{{ROOT}}manual/running/">Running</a></td><td><a href="{{ROOT}}manual/strict/">TLA⁺ or TLC</a>, <a href="{{ROOT}}manual/symbolic/">Symbolic</a>, <a href="{{ROOT}}manual/typecheck/">Type Checking</a>, <a href="{{ROOT}}manual/limitations/">Limitations</a></td></tr>
    <tr><td><strong>Manage checkers</strong></td><td><a href="{{ROOT}}manual/backends/">-backend</a></td><td></td></tr>
    <tr><td><strong>Share modules</strong></td><td><a href="{{ROOT}}manual/packages/">tlasm</a></td><td><a href="{{ROOT}}reference/tlasm/">The tlasm Standard</a></td></tr>
    <tr><td><strong>Prove</strong></td><td><a href="{{ROOT}}reference/manyan-sem/">manyan-sem</a></td><td><a href="{{ROOT}}reference/manyanlib/">Manyanlib</a>, <a href="{{ROOT}}proofs/prove/">manyan-sem prove</a></td></tr>
    <tr><td><strong>Use Python or embed</strong></td><td><a href="{{ROOT}}python/">Python</a></td><td><a href="{{ROOT}}manual/library/">C API</a>, <a href="{{ROOT}}reference/frontend/">Frontends</a>, <a href="{{ROOT}}manual/mcp/">MCP</a></td></tr>
    <tr><td><strong>Try it in a browser</strong></td><td><a href="{{ROOT}}playground/">Playground</a></td><td></td></tr>
  </tbody>
</table>
<p>The <a href="{{ROOT}}reference/standard/">TLA⁺ Standard</a> has the exact rules. <a href="{{ROOT}}manual/testing/">Testing</a> says how TLC 1.8.0 and Apalache 0.63.0 check them, and <a href="{{ROOT}}benchmarks/">Benchmark</a> compares the speed with TLC's.</p>

<h2 id="name">The Name</h2>
<p>Manyan (曼衍, <em>màn yǎn</em>, said "mahn-yen") comes from Zhuangzi's Qi Wu Lun: “和之以天倪，因之以曼衍.” It evokes continuous unfolding and transformation, as of the states of a system.</p>
""",
        },
        {
            "section": "Start",
            "tab": "start",
            "slug": "get-started/why",
            "title": "Why Manyan?",
            "description": "Why an independent TLA⁺ model checker: TLC's answers and output, without a JVM, fast, deterministic in parallel, and embeddable.",
            "keywords": "why motivation tlc apalache jvm compatibility deterministic parallel embeddable",
            "body": f"""
<p>Manyan is the TLC people run every day, made to start instantly, need nothing installed, and embed in other tools. It does not extend the TLA⁺ language or fork TLC or Apalache: they are its reference oracles.</p>

<h2 id="compatible">Compatible with TLC and Apalache</h2>
<p>Manyan accepts TLC-style TLA⁺ modules and <code>.cfg</code> files. Its default output and exit statuses are tested against TLC, so it runs in existing scripts and CI. <code>-symbolic</code> and <code>-typecheck</code> give the outcomes of Apalache's <code>check</code> and <code>typecheck</code>, its counterexamples in ITF, and its type errors. What it leaves out of TLC is left out by decision: see <a href="{{ROOT}}manual/limitations/">Limitations</a> and <a href="{{ROOT}}benchmarks/apalache-gaps/">Apalache Gaps</a>.</p>

<h2 id="fast">Fast Startup and Checking</h2>
<p>A small native executable avoids the JVM's startup, and checking is several times as fast as TLC on the included models (<a href="{{ROOT}}benchmarks/">Benchmark</a>). Performance depends on the specification and the hardware; <a href="{{ROOT}}benchmarks/optimizations/">Optimizations</a> records how the numbers were reached.</p>

<h2 id="deterministic">Deterministic Parallel Checking</h2>
<p><code>-workers N</code> explores states in parallel. Manyan merges results in one worker's order, so the violation and trace it reports are the same for any number of workers.</p>

<h2 id="embeddable">Small and Embeddable</h2>
<p>The checker is written in C11, its core a library in one file, <code>manyan.c</code>, with no runtime or dependencies. <code>manyan.h</code> exposes it as a C API, and <code>manyan-std.c</code> adds the operators TLC computes in Java on that same API. <a href="https://tanny.julin.ai/" target="_blank" rel="noopener">Tanny</a> links it in process to model-check Python specifications.</p>

<h2 id="beyond">Beyond Checking</h2>
<p><code>manyan -backend</code> <a href="{{ROOT}}manual/backends/">runs other checkers</a>, pinned per project. tlasm <a href="{{ROOT}}manual/packages/">shares modules</a> as packages. <a href="{{ROOT}}reference/manyan-sem/">manyan-sem</a> and <a href="{{ROOT}}reference/manyanlib/">Manyanlib</a> give TLA⁺'s semantics in Lean 4, with proofs. Python, Rust and JavaScript programs use Manyan as a library.</p>

<h2 id="comparison">How It Compares</h2>
<table>
  <thead><tr><th></th><th>TLC</th><th>Apalache</th><th>Manyan</th></tr></thead>
  <tbody>
    <tr><td>Runs on</td><td>A JVM</td><td>A JVM</td><td>A native binary, or WebAssembly</td></tr>
    <tr><td>Explicit-state checking</td><td>Yes</td><td>No</td><td>Yes, with TLC's output</td></tr>
    <tr><td>Symbolic checking</td><td>No</td><td>Yes</td><td>Experimental, with Apalache's outcomes</td></tr>
    <tr><td>Type checking</td><td>No</td><td>Yes</td><td>Experimental, with Apalache's outcomes</td></tr>
    <tr><td>Embedding</td><td>Java</td><td>Java</td><td>A C API; Python, Rust and JavaScript</td></tr>
  </tbody>
</table>

{_admonition("important", "The oracles decide", '<p>Every choice the language leaves open is TLC 1.8.0&rsquo;s, and the expected outputs in the tests come from TLC or Apalache, or say why they differ. <a href="{ROOT}manual/testing/">Testing</a> lists how: over 2,000 conformance models, random expressions and simulations compared with TLC, and a reference semantics in Lean 4.</p>')}
""",
        },
        {
            "section": "Start",
            "tab": "start",
            "slug": "get-started/install",
            "title": "Installation",
            "description": "Install Manyan with one shell command or from PyPI, npm or cargo, download a release for macOS, Linux or Windows, or build it with a C11 compiler.",
            "keywords": "install curl sh pip uv npm npx wasm cargo release build make c11",
            "body": f"""
<p>Manyan is one executable with no dependencies. Each way below installs the same checker.</p>

<h2 id="script">1. The Install Script</h2>
{_code("bash", "curl -fsSL https://manyan.julin.ai/install.sh | sh")}
<p>On macOS and Linux. It puts the release's binary in <code>~/.local/bin</code>, after checking it against the release's checksums. <code>MANYAN_VERSION</code> picks a version and <code>MANYAN_INSTALL_DIR</code> another directory.</p>

<h2 id="pypi">2. From PyPI</h2>
{_code("bash", '''pip install manyan
# or, as a tool on your PATH:
uv tool install manyan''')}

<h2 id="npm">3. From npm</h2>
{_code("bash", "npx @soasme/manyan-cli DieHard  # the binary")}
<p>The command, as the release has it. npm installs only the binary of your platform, from an optional package such as <code>@soasme/manyan-cli-linux-x64</code>, so do not install with <code>--no-optional</code>. For a web page or Node.js, add the WebAssembly package:</p>
{_code("bash", "npm install @soasme/manyan")}
<p>Manyan compiled to WebAssembly, for a web page or Node.js, on files given in memory. It runs one worker, as WebAssembly cannot fork. The <a href="{{ROOT}}playground/">Playground</a> runs it.</p>

<h2 id="cargo">4. From crates.io</h2>
{_code("bash", '''cargo install manyan-cli      # the binary
cargo add manyan              # Rust, in process''')}

<h2 id="releases">5. A Release Binary</h2>
<p>Each <a href="{REPO}/releases" target="_blank" rel="noopener">release</a> has <code>manyan</code> built for macOS, Linux and Windows.</p>

<h2 id="source">6. From Source</h2>
{_code("bash", f'''git clone {REPO}.git
cd manyan
make                          # builds ./manyan; needs a C11 compiler
sudo make install             # the command, the C library and its headers, under /usr/local
# or: make install PREFIX=~/.local''')}
<p><a href="{{ROOT}}manual/building/">Building</a> says how <code>make</code> builds it profile-guided, and what it needs.</p>

<h2 id="lean">7. The Lean Library</h2>
<p>Manyanlib, the reference semantics <code>-strict</code> follows, is a Lean 4 library. A Lean project requires it at a release's tag, in <code>lakefile.toml</code>:</p>
{_code("toml", f'''[[require]]
name = "manyanlib"
git = "{REPO}"
rev = "v{version}"''')}
<p><a href="{{ROOT}}reference/manyanlib/">Manyanlib</a> says which toolchain to use and how to evaluate and check with it. Each release also has <code>manyan-sem</code>, the same semantics as a program, for Linux and macOS.</p>

<h2 id="check">Check the Install</h2>
{_code("bash", f'''$ manyan -version
manyan version {version}''')}
""",
        },
        {
            "section": "Start",
            "tab": "start",
            "slug": "get-started/quickstart",
            "title": "Quick Start",
            "description": "Check your first TLA⁺ spec with Manyan, read its counterexample, and run it with workers and simulation.",
            "keywords": "quickstart tutorial diehard tla+ cfg workers simulate fmt",
            "body": f"""
<p>This walkthrough checks <code>DieHard</code>, the water-jug puzzle, and reads the counterexample Manyan gives. If you have nothing installed, run it in the <a href="{{ROOT}}playground/">Playground</a>.</p>

<h2 id="write-a-spec">1. Write a Spec and Its Configuration</h2>
<p>Save the module and its model configuration side by side:</p>
{die_hard_tla}
{die_hard_cfg}

<h2 id="check">2. Check It</h2>
{die_hard_run}
<p><code>NotSolved</code> says the big jug never holds 4 gallons, and Manyan found the shortest behavior that breaks it: a solution to the puzzle. The exit status is <code>12</code>, an invariant is violated; see <a href="{{ROOT}}manual/exit-statuses/">Exit Statuses</a>.</p>

<h2 id="workers">3. Check With Workers</h2>
{_code("bash", "$ manyan -workers auto DieHard   # one worker per core")}
<p>The output is the same for any number of workers: the same violation, and the same trace.</p>

<h2 id="simulate">4. Simulate</h2>
{
                _code(
                    "bash",
                    f'''$ manyan -simulate num=2 -depth 5 -seed 1 DieHard
manyan version {version}
Computed 1 initial states...
Finished computing initial states: 1 distinct state generated.
Progress: 11 states checked, 2 traces generated (trace length: mean=5, var(x)=0, sd=0)
The number of states generated: 11
Simulation using seed 1 and aril 0''',
                )
            }
<p>For a seed, Manyan draws the same behaviors TLC draws. See <a href="{{ROOT}}manual/simulation/">Simulation</a>.</p>

<h2 id="format">5. Format and Lint</h2>
{_code("bash", '''$ manyan -fmt DieHard.tla    # the module in one canonical layout
$ manyan -lint DieHard       # SANY's checks, without a model''')}

<p>Next: every option in <a href="{{ROOT}}manual/running/">Running</a>, or the <a href="{{ROOT}}manual/configuration/">Model Configuration</a>.</p>
""",
        },
        md["manual/building"],
        {
            "section": "Start",
            "tab": "playground",
            "slug": "playground",
            "title": "Playground",
            "description": "Check a TLA⁺ spec in your browser with Manyan compiled to WebAssembly, as TLC would: nothing to install.",
            "keywords": "playground browser wasm webassembly try online editor trace",
            "wide": True,
            "body": (DOCS / "playground.html").read_text(encoding="utf-8"),
        },
        # Check specs
        md["manual/running"],
        md["manual/configuration"],
        md["manual/checks"],
        md["manual/vacuity"],
        md["manual/simulation"],
        md["manual/trace-validation"],
        md["manual/mbt"],
        md["manual/workers"],
        md["manual/distributed"],
        md["manual/limits"],
        md["manual/exit-statuses"],
        md["manual/strict"],
        md["manual/machine-closure"],
        md["manual/hidden-variables"],
        md["manual/lint-fmt"],
        md["manual/symbolic"],
        md["benchmarks/apalache-gaps"],
        md["manual/typecheck"],
        md["manual/limitations"],
        # Checkers and packages
        md["manual/backends"],
        md["manual/packages"],
        md["reference/tlasm"],
        # Semantics and proofs
        md["reference/manyan-sem"],
        md["reference/manyanlib"],
        md["proofs/prove"],
        # Python and embedding
        md["python"],
        md["python/pyspec"],
        md["javascript"],
        md["rust"],
        md["manual/library"],
        md["reference/frontend"],
        md["manual/mcp"],
        # Reference
        md["reference/standard"],
        md["reference/output"],
        md["reference/types"],
        md["reference/std"],
        # Internals
        md["manual/testing"],
        md["benchmarks"],
        md["benchmarks/full"],
        md["benchmarks/symbolic"],
        md["benchmarks/etcd"],
        md["benchmarks/optimizations"],
        md["reference/ee-design"],
        md["internals/layout"],
        md["internals/pairs"],
        md["reference/specular"],
        # Project
        md["users"],
        md["roadmap"],
        md["changelog"],
    ]
