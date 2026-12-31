# tlasm end-to-end probe (release-0.39.1)

`probe.sh MANYAN WORKDIR` adds CommunityModules (202612160103) and React.tla (v0.4.0),
then checks `specs/` in each way. `out/results.tsv`: spec, way, exit code, verdict, first error lines.
Specs: FSE, Fn, Seq, SeqBad (violates on purpose), IO (needs `-allow-io`), MissedUpdate (React.tla's
example at v0.4.0; violates by design), Both (React + SequencesExt + FiniteSetsExt).
Bare TLC = tla2tools.jar of the installed `tlc` backend, `-DTLA-Library=tlasm_modules`; no jars
are in `tlasm_modules` (the dir holds none), so the CommunityModules Java overrides come from that jar.
Packages used: pip `manyan` 0.39.0, npm `@soasme/manyan` 0.39.0 (`manyan-wasm`), `cargo install manyan-cli` 0.39.0.

Exit codes (spec x way), TLC = bare-tlc column:

| spec | native | from parent | -backend tlc | tlc from parent | tlc-rs | apalache | bare TLC | after rm + sync -frozen |
|---|---|---|---|---|---|---|---|---|
| FSE | 0 | 0 | 0 | 150 | 150 | 255 | 0 | 0 |
| Fn | 0 | 0 | 0 | 150 | 150 | 255 | 0 | 0 |
| Seq | 0 | 0 | 0 | 150 | 150 | 255 | 0 | 0 |
| SeqBad | 12 | 12 | 12 | 150 | 150 | 255 | 12 | 12 |
| IO | 75 (0 with -allow-io) | 75 | 75 | 150 | 150 | 255 | 75 (different error) | 75 |
| MissedUpdate | 12 | 12 | 12 | 150 | 150 | 255 | 12 | 12 |
| Both | 12 | 12 | 12 | 150 | 150 | 255 | 12 | 12 |

Packages (`-add` both, then native check of FSE, Fn, MissedUpdate): pip 0,0,0,0 / 0,0,12 (same as C);
npm: `-add` exits 1 (`unrecognized option: -add`), checks 150; cargo: `manyan-cli` exits 1 downloading
its binary (`invalid peer certificate: UnknownIssuer`: this sandbox's proxy CA, not checked further).
