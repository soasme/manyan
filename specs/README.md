# Design specs

One TLA⁺ spec for each feature, at the level a user sees it: its state, its
steps, the crashes and races between them, and its guarantees as invariants
(and properties where liveness matters). A new feature gets its spec before its
implementation; an implementation PR links it. Specular scans check the code
against it later.

`specs/FEATURE/Module.tla` is a spec. `Module.cfg` is its config, and
`Module_NAME.cfg` any more, each small enough to check in minutes.

```
make test-specs        # every config must pass in ./manyan
make test-specs-tlc    # and TLC (make tla-tools) must print the same report
```

CI (`.github/workflows/specs.yml`) runs both on a change under `specs/`.

| Spec | Guarantees | Configs | CI job |
|---|---|---|---|
