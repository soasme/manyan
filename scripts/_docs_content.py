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
    ("manual/building", "Building", "Manual", "manual",
     "Build Manyan from source with a C11 compiler, profile-guided; install it, or use the PyPI and npm packages.",
     "manual.md", "Building"),
    ("manual/running", "Running", "Manual", "manual",
     "Manyan's command line: every option, the files it reads, and what it prints.",
     "manual.md", "Running"),
    ("manual/packages", "Packages: tlasm", "Manual", "manual",
     "tlasm takes TLA⁺ modules from git repositories, at their tags, into a project's tlasm_modules/, with manyan -add, -remove, -lock and -sync.",
     "manual.md", "Packages: tlasm"),
    ("manual/backends", "Other Checkers: -backend", "Manual", "manual",
     "manyan -backend runs TLC, Apalache, tlc-rs and other checkers with Manyan's options, installed and pinned per project, as rustup and uv do.",
     "backends.md", None),
    ("manual/configuration", "Model Configuration", "Manual", "manual",
     "The model configuration file: CONSTANT, INIT and NEXT or SPECIFICATION, INVARIANT, PROPERTY, SYMMETRY, VIEW and the rest.",
     "manual.md", "Model configuration"),
    ("manual/checks", "What Is Checked", "Manual", "manual",
     "Assumptions, invariants, action properties, deadlock and temporal properties under fairness, as TLC checks them.",
     "manual.md", "What is checked"),
    ("manual/vacuity", "Vacuity", "Manual", "manual",
     "-vacuity warns, after a check that finds no error, of what may have passed for want of anything to check.",
     "manual.md", "Vacuity: -vacuity"),
    ("manual/trace-validation", "Trace Validation", "Manual", "manual",
     "-validateTrace checks that a spec has a behavior whose states are a trace's, as for the logs of MongoDB, Azure CCF and etcd/raft.",
     "manual.md", "Trace validation"),
    ("manual/mbt", "Model-Based Testing", "Manual", "manual",
     "Generate tests of a system from its spec: Python's manyan.mbt steps a spec in the process.",
     "manual.md", "Model-based testing"),
    ("manual/mcp", "MCP Server", "Manual", "manual",
     "manyan -mcp serves the Model Context Protocol, for an agent to check, simulate and explore specs.",
     "manual.md", "MCP"),
    ("manual/simulation", "Simulation", "Manual", "manual",
     "Random simulation with -simulate and -generate, drawing the same behaviors as TLC for a seed.",
     "manual.md", "Simulation"),
    ("manual/symbolic", "Symbolic Checking", "Manual", "manual",
     "Experimental: -symbolic checks bounded behaviors with a SAT solver, as Apalache does.",
     "manual.md", "Symbolic checking (experimental)"),
    ("manual/typecheck", "Type Checking", "Manual", "manual",
     "Experimental: -typecheck checks types and @type annotations as Apalache's type checker does.",
     "manual.md", "Type checking (experimental)"),
    ("manual/exit-statuses", "Exit Statuses", "Manual", "manual",
     "Manyan's exit statuses, the same as TLC's, so scripts and CI written for TLC run it unchanged.",
     "manual.md", "Exit statuses"),
    ("manual/limits", "Limits", "Manual", "manual",
     "-timeout and -memory end a check that would take more, with its counts so far and exit status 124 or 125.",
     "manual.md", "Limits"),
    ("manual/workers", "Workers", "Manual", "manual",
     "Parallel checking with -workers: deterministic, with the same violation and trace for any number of workers.",
     "manual.md", "Workers"),
    ("manual/distributed", "Workers on Other Machines", "Manual", "manual",
     "As TLC's distributed mode: -coordinator and -join expand a check's states on other machines.",
     "manual.md", "Workers on other machines"),
    ("manual/library", "C Library", "Manual", "manual",
     "Embed Manyan with its C API: check a spec in process and define native operators.",
     "manual.md", "Library"),
    ("manual/testing", "Testing", "Manual", "manual",
     "How Manyan is tested against TLC and Apalache: conformance suites, fuzzing, and reference semantics.",
     "manual.md", "Testing"),
    ("manual/hidden-variables", "Hidden Variables: \\EE", "Manual", "manual",
     "-strict checks \\EE h : F for a safety F over a small finite domain of the hidden variable.",
     "manual.md", "Hidden variables: \\EE"),
    ("manual/machine-closure", "Machine Closure: -strict -lint", "Manual", "manual",
     "-strict -lint warns where a specification may not be machine closed: a fairness condition that adds safety.",
     "manual.md", "Machine closure: -strict -lint"),
    ("manual/strict", "TLA⁺ or TLC: -strict", "Manual", "manual",
     "By default Manyan answers as TLC; with -strict, as TLA⁺ and manyan-sem do: what it is, how it works, and a table of each difference.",
     "strict.md", None),
    ("manual/limitations", "Limitations", "Manual", "manual",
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
    ("reference/manyanlib", "Manyanlib: the Lean Library", "Reference", "reference",
     "TLA⁺'s semantics as a Lean 4 library: evaluate expressions, check models as TLC does, and the theorems behind the answers.",
     "manyanlib.md", None),
    ("reference/tlasm", "The tlasm Standard", "Reference", "reference",
     "tlasm, the TLA⁺ spec manager: tlasm.json, tlasm.lock, how versions resolve, and the tlasm_modules directory, for any tool to implement.",
     "tlasm.md", None),
    ("reference/ee-design", "\\EE under -strict: Design", "Reference", "reference",
     "How -strict checks \\EE h : F: the search over a state and the set of values h may have, and its cost.",
     "ee-design.md", None),
    ("reference/frontend", "Writing a Frontend for Manyan", "Reference", "reference",
     "Build a model in memory through manyan.h's IR, from C, Rust, Python or JavaScript, and check it with no TLA⁺ text.",
     "frontend.md", None),
    ("reference/specular", "Specular Findings", "Reference", "reference",
     "Every bug Specular, an AI agent that models the code in TLA⁺, has found in Manyan: its issue, fix, release and models.",
     "specular.md", None),
    ("reference/manyan-sem", "manyan-sem: Checking a Checker", "Reference", "reference",
     "manyan-sem, the reference semantics as a program, checks any model checker's counterexamples against TLA⁺.",
     "reference.md", None),
    ("benchmarks", "Benchmark", "Benchmarks", "benchmarks",
     "Manyan against TLC on the bench specs, with 1 worker and with 8: wall-clock seconds and speedups.",
     "benchmark.md", None),
    ("benchmarks/full", "Full Benchmark", "Benchmarks", "benchmarks",
     "Manyan against TLC on the models of tlaplus/Examples: does it print what TLC prints on specs it was not written for?",
     "fullbench.md", None),
    ("benchmarks/symbolic", "Symbolic Benchmark", "Benchmarks", "benchmarks",
     "-symbolic against Apalache on the models of tlaplus/Examples that Apalache checks.",
     "symbolic-bench.md", None),
    ("benchmarks/etcd", "etcd Trace Validation", "Benchmarks", "benchmarks",
     "etcd's raft trace validation, run with Manyan and with TLC.",
     "etcd.md", None),
    ("benchmarks/optimizations", "Optimizations", "Benchmarks", "benchmarks",
     "What made Manyan fast, what was tried and gave nothing, and how to measure.",
     "optimizations.md", None),
    ("benchmarks/apalache-gaps", "Apalache Gaps", "Benchmarks", "benchmarks",
     "What -symbolic does not yet do that Apalache 0.63.0 does, measured on Apalache's own tests.",
     "apalache-gaps.md", None),
    ("users", "Who Uses Manyan", "Project", "get-started",
     "Projects that run Manyan: Specular, tla-py and FuzzTLA, and how each uses it.",
     "users.md", None),
    ("roadmap", "Roadmap", "Project", "get-started",
     "Where Manyan is going: the same as TLC, fast where TLC is slow, and embeddable.",
     "roadmap.md", None),
    ("changelog", "Changelog", "Project", "get-started",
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
        # =====================================================================
        # SECTION 1: GET STARTED
        # =====================================================================
        {
            "section": "Get Started",
            "tab": "get-started",
            "slug": "",
            "title": "Manyan",
            "description": "A fast model checker for TLA⁺, compatible with TLC and Apalache: the same semantics, output and exit statuses, without a JVM.",
            "keywords": "manyan tla+ model checker tlc apalache formal verification c11 wasm",
            "body": f"""
<p class="lead"><strong>A fast model checker for TLA⁺, compatible with TLC and Apalache.</strong>
Manyan checks TLA⁺ specifications and model configurations as TLC does, with the same semantics, output and exit statuses,
and checks them symbolically and type-checks them as Apalache does, without a JVM.</p>

<ul class="plain-points">
  <li><strong>Compatible.</strong> TLC 1.8.0 and Apalache 0.63.0 are its oracles: every expected output in its tests comes from them.</li>
  <li><strong>Fast.</strong> A small native executable: no JVM to start, and several times as fast as TLC on the <a href="{{ROOT}}benchmarks/">benchmark</a>.</li>
  <li><strong>Embeddable.</strong> One C11 file with no dependencies, a <a href="{{ROOT}}manual/library/">C API</a>, and a WebAssembly build for the browser.</li>
</ul>

<p class="quick-links">
  <a href="{{ROOT}}get-started/quickstart/">Quick Start &rarr;</a> &middot;
  <a href="{{ROOT}}playground/">Playground &rarr;</a> &middot;
  <a href="{{ROOT}}manual/running/">Manual</a> &middot;
  <a href="{{ROOT}}reference/standard/">TLA⁺ Standard</a>
</p>

<h2 id="install">Installation</h2>
{_code("bash", '''pip install manyan            # or: uv tool install manyan
npm install @soasme/manyan    # compiled to WebAssembly, for a web page or Node.js''')}

<h2 id="at-a-glance">At a Glance</h2>
<p>Measure 4 gallons with a 3-gallon jug and a 5-gallon jug. The invariant <code>NotSolved</code> says it cannot be done, so its counterexample is a solution:</p>
{die_hard_tla}
{die_hard_cfg}
{die_hard_run}
<p>The output and the exit status (<code>12</code>, an invariant is violated) are TLC's, so scripts and CI written for TLC run Manyan as they run TLC.</p>

<h2 id="modes">What It Does</h2>
<table>
  <thead><tr><th>Mode</th><th>Option</th><th>Learn More</th></tr></thead>
  <tbody>
    <tr><td><strong>Model checking</strong>, as TLC</td><td><code>manyan SPEC</code>, <code>-workers N</code></td><td><a href="{{ROOT}}manual/checks/">What Is Checked</a></td></tr>
    <tr><td><strong>Simulation</strong>, as TLC</td><td><code>-simulate</code>, <code>-generate</code></td><td><a href="{{ROOT}}manual/simulation/">Simulation</a></td></tr>
    <tr><td><strong>Symbolic checking</strong>, as Apalache (experimental)</td><td><code>-symbolic</code></td><td><a href="{{ROOT}}manual/symbolic/">Symbolic Checking</a></td></tr>
    <tr><td><strong>Type checking</strong>, as Apalache (experimental)</td><td><code>-typecheck</code></td><td><a href="{{ROOT}}manual/typecheck/">Type Checking</a></td></tr>
    <tr><td><strong>Formatting and linting</strong></td><td><code>-fmt</code>, <code>-lint</code></td><td><a href="{{ROOT}}manual/running/">Running</a></td></tr>
    <tr><td><strong>TLA⁺'s answers</strong> where TLC's differ</td><td><code>-strict</code></td><td><a href="{{ROOT}}manual/strict/">TLA⁺ or TLC</a></td></tr>
    <tr><td><strong>TLA⁺'s semantics in Lean</strong>, proved</td><td>Manyanlib, <code>manyan-sem</code></td><td><a href="{{ROOT}}reference/manyanlib/">Manyanlib</a></td></tr>
  </tbody>
</table>

<h2 id="next-steps">Where to Start</h2>
<ul>
  <li><strong>Nothing installed?</strong> Check a spec in the <a href="{{ROOT}}playground/">Playground</a>, in your browser.</li>
  <li><strong>Ready to install?</strong> Follow <a href="{{ROOT}}get-started/install/">Installation</a> and the <a href="{{ROOT}}get-started/quickstart/">Quick Start</a>.</li>
  <li><strong>Coming from TLC?</strong> Read <a href="{{ROOT}}manual/running/">Running</a> and <a href="{{ROOT}}manual/limitations/">Limitations</a>.</li>
  <li><strong>Want the exact rules?</strong> Read <a href="{{ROOT}}reference/standard/">The Manyan TLA⁺ Standard</a>.</li>
  <li><strong>Working in Lean?</strong> Add <a href="{{ROOT}}reference/manyanlib/">Manyanlib</a>, TLA⁺'s semantics as a library.</li>
</ul>

<h2 id="name">The Name</h2>
<p>Manyan (曼衍, <em>màn yǎn</em>, said "mahn-yen") comes from Zhuangzi's Qi Wu Lun: “和之以天倪，因之以曼衍.” It evokes continuous unfolding and transformation, as of the states of a system.</p>
""",
        },
        {
            "section": "Get Started",
            "tab": "get-started",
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
<p>The checker is written in C11, its core in one file, <code>manyan.c</code>, with no runtime or dependencies. <code>manyan.h</code> exposes it as a C API, and <code>manyan-std.c</code> adds the operators TLC computes in Java on that same API. <a href="https://tanny.julin.ai/" target="_blank" rel="noopener">Tanny</a> links it in process to model-check Python specifications.</p>

<h2 id="comparison">How It Compares</h2>
<table>
  <thead><tr><th></th><th>TLC</th><th>Apalache</th><th>Manyan</th></tr></thead>
  <tbody>
    <tr><td>Runs on</td><td>A JVM</td><td>A JVM</td><td>A native binary, or WebAssembly</td></tr>
    <tr><td>Explicit-state checking</td><td>Yes</td><td>No</td><td>Yes, with TLC's output</td></tr>
    <tr><td>Symbolic checking</td><td>No</td><td>Yes</td><td>Experimental, with Apalache's outcomes</td></tr>
    <tr><td>Type checking</td><td>No</td><td>Yes</td><td>Experimental, with Apalache's outcomes</td></tr>
    <tr><td>Embedding</td><td>Java</td><td>Java</td><td>A C API</td></tr>
  </tbody>
</table>

{_admonition("important", "The oracles decide", '<p>Every choice the language leaves open is TLC 1.8.0&rsquo;s, and every expected output in the tests comes from TLC or Apalache. <a href="{ROOT}manual/testing/">Testing</a> lists how: over 800 conformance models, random expressions and simulations compared with TLC, and a reference semantics in Lean 4.</p>')}
""",
        },
        {
            "section": "Get Started",
            "tab": "get-started",
            "slug": "get-started/install",
            "title": "Installation",
            "description": "Install Manyan from PyPI or npm, download a release for macOS, Linux or Windows, or build it with a C11 compiler.",
            "keywords": "install pip uv npm wasm release build make c11",
            "body": f"""
<p>Manyan is one executable with no dependencies. Each way below installs the same checker.</p>

<h2 id="pypi">1. From PyPI</h2>
{_code("bash", '''pip install manyan
# or, as a tool on your PATH:
uv tool install manyan''')}

<h2 id="npm">2. From npm (WebAssembly)</h2>
{_code("bash", "npm install @soasme/manyan")}
<p>Manyan compiled to WebAssembly, for a web page or Node.js, on files given in memory. It runs one worker, as WebAssembly cannot fork. The <a href="{{ROOT}}playground/">Playground</a> runs it.</p>

<h2 id="releases">3. A Release Binary</h2>
<p>Each <a href="{REPO}/releases" target="_blank" rel="noopener">release</a> has <code>manyan</code> built for macOS, Linux and Windows.</p>

<h2 id="source">4. From Source</h2>
{_code("bash", f'''git clone {REPO}.git
cd manyan
make                          # builds ./manyan; needs a C11 compiler
make install                  # installs to /usr/local/bin
make install PREFIX=~/.local  # or to ~/.local/bin''')}
<p><a href="{{ROOT}}manual/building/">Building</a> says how <code>make</code> builds it profile-guided, and what it needs.</p>

<h2 id="lean">5. The Lean Library</h2>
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
            "section": "Get Started",
            "tab": "get-started",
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
        # =====================================================================
        # SECTION 2: MANUAL
        # =====================================================================
        md["manual/building"],
        md["manual/running"],
        md["manual/packages"],
        md["manual/backends"],
        md["manual/configuration"],
        md["manual/checks"],
        md["manual/vacuity"],
        md["manual/trace-validation"],
        md["manual/mbt"],
        md["manual/mcp"],
        md["manual/simulation"],
        md["manual/symbolic"],
        md["manual/typecheck"],
        md["manual/exit-statuses"],
        md["manual/limits"],
        md["manual/workers"],
        md["manual/distributed"],
        md["manual/library"],
        md["manual/testing"],
        md["manual/hidden-variables"],
        md["manual/machine-closure"],
        md["manual/strict"],
        md["manual/limitations"],
        # =====================================================================
        # SECTION 3: REFERENCE
        # =====================================================================
        md["reference/standard"],
        md["reference/output"],
        md["reference/types"],
        md["reference/std"],
        md["reference/manyanlib"],
        md["reference/tlasm"],
        md["reference/ee-design"],
        md["reference/frontend"],
        md["reference/manyan-sem"],
        md["reference/specular"],
        # =====================================================================
        # SECTION 4: BENCHMARKS
        # =====================================================================
        md["benchmarks"],
        md["benchmarks/full"],
        md["benchmarks/symbolic"],
        md["benchmarks/etcd"],
        md["benchmarks/optimizations"],
        md["benchmarks/apalache-gaps"],
        # =====================================================================
        # SECTION 5: PROJECT
        # =====================================================================
        md["users"],
        md["roadmap"],
        md["changelog"],
        # =====================================================================
        # SECTION 6: INTERACTIVE
        # =====================================================================
        {
            "section": "Interactive",
            "tab": "playground",
            "slug": "playground",
            "title": "Playground",
            "description": "Check a TLA⁺ spec in your browser with Manyan compiled to WebAssembly, as TLC would: nothing to install.",
            "keywords": "playground browser wasm webassembly try online editor trace",
            "wide": True,
            "body": (DOCS / "playground.html").read_text(encoding="utf-8"),
        },
    ]
