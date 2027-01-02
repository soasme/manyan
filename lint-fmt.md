# Linting and formatting

Both read a module alone, with no configuration and no model checking.

## -lint

`-lint` checks syntax, semantics, levels and warnings as SANY does:

```sh
manyan -lint Spec
```

It exits 0 when there is no error, and 150 on an error. For a module with an
unknown operator it prints:

```
manyan version 0.36.0
Semantic errors:

*** Errors: 1

line 4, col 8 to line 4, col 8 of module L

Unknown operator: `y'.

Error: Parsing or semantic analysis failed.
```

With `-strict`, it also warns where a specification may not be
[machine closed](manual.md#machine-closure--strict--lint). The
[output specification](standards/output.md#9-linting) defines what it prints.

## -fmt

`-fmt` writes the module to standard output in one layout. It keeps comments,
proofs and meaning, and formatting its output again changes nothing.

```sh
manyan -fmt Spec.tla > formatted.tla
```

A module that does not parse prints its error as `-lint` does, and exits 150.
