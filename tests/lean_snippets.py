"""Each ```lean block of the Markdown files git tracks that is a whole file,
one starting with `import`, compiles against Manyanlib as built: `lake env
lean` on it, with no error. Other blocks are excerpts. Exits 1 if one fails."""
import pathlib, re, subprocess, sys, tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

fail = 0
files = subprocess.run(['git', 'ls-files', '*.md'], capture_output=True, text=True, check=True).stdout.split()
with tempfile.TemporaryDirectory() as d:
    for f in files:
        text = pathlib.Path(f).read_text()
        for m in re.finditer(r'```lean\n(import .*?)```', text, re.S):
            line = text[:m.start()].count('\n') + 1
            p = pathlib.Path(d) / 'Snippet.lean'
            p.write_text(m.group(1))
            r = subprocess.run(['lake', 'env', 'lean', str(p)], capture_output=True, text=True)
            if r.returncode != 0 or 'error' in r.stdout:
                print(f'{f}:{line}: does not compile\n{r.stdout}{r.stderr}')
                fail = 1
sys.exit(fail)
