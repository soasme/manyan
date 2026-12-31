#!/bin/sh
# Checks a backend registry against docs/backend-registry.md:
#   run.sh BASE [--sample N] [--since OLD_REGISTRY_JSON]
exec python3 "$(dirname "$0")/check.py" "$@"
