#!/bin/bash
# Prints "false" when a pull request changes docs only, "true" otherwise.
# Run in a checkout of the pull request's merge commit, two commits deep.
# These count as code, since a test reads them: docs/manual.md (tests/fuzz.py)
# and a Markdown file with a ```lean block (tests/lean_snippets.py).
set -eu
code=false
while IFS= read -r file; do
  case "$file" in
    docs/manual.md) code=true ;;
    *.md) [ -f "$file" ] && grep -q '^```lean' "$file" && code=true ;;
    docs/* | .specular/*) ;;
    *) code=true ;;
  esac
done < <(git diff --name-only HEAD^1 HEAD)
echo "$code"
