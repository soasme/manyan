# tlasm outreach drafts

One issue draft per registry checker, asking its authors to search `tlasm_modules/` natively (level 1 of [docs/tlasm-for-checkers.md](../../../docs/tlasm-for-checkers.md)). The owner sends them. Nothing here has been posted anywhere.

## How the drafts were made

- The versions and commits are the ones in the registry index of tlaplus-mc-standalone, release 20261231.3. I read each checker at that commit, from a tarball of the commit, and every permalink points at it. Several of the checkouts beside manyan are at other commits. For example tlc-rs is at v0.10.1 and the registry serves 0.9.1. bbcvc/tla-rs and fabracht/tla-rs are not checked out at all.
- Every Try-it block was run in this session with a `manyan` built from the branch of #2086 (`make manyan` on `tlasm-bk-paths`, head 359aa4c5f). That binary prints `manyan version 0.39.1`, because the branch does not bump the version. The drafts say `pip install 'manyan>=0.39.3'`, which is the release that carries #2086. It comes later today, so that line does not run until then. I also ran the blocks of tla-lean, tlc and apalache again from the draft text, minus the pip line, in empty directories. They gave the same results.
- The exit code is what `manyan -backend` returned. The verdict is the checker's own line. The last column of the table is the same command with `tlasm_modules/` removed, as a control.
- The spec extends `Quorum` from CommunityModules and `ReactElements` from React.tla. Six checkers bundle the CommunityModules (dive, everystate, fasttlc, statehound, tlx, warpspec) and passed with `Quorum` alone and no `tlasm_modules/`, so the spec needs a module they do not bundle. Apalache cannot type `ReactElements` without annotations, so its spec extends `Quorum` only.
- The issues for tlc-static and stla ask for no patch in their own repositories, because their lookup code is upstream TLC, or generated from it. Both refer to the request made of TLC itself, so send the TLC one first.
- The links to `specs/backend-library/` point at `main`. That directory is on `main` only after #2086 merges.
- What I did not do: build any checker from source, or run a change to one. The place to change in each draft is from reading the code. Where a change is more than a few lines, the draft says so and why.
- I ran statehound 0.4.2 directly with `-I tlasm_modules`, which is the one direct run. The other statements about what a checker does come from its source.

## Table

Checkers with no way at all to give a module directory come first, as in #2086.

| checker | repository | today's way | Try-it exit and verdict | without `tlasm_modules/` | draft |
|---|---|---|---|---|---|
| aemiformal 1.2.0 | [g-cqd/AemiFormal](https://github.com/g-cqd/AemiFormal) | none | 1, `` aformal: evaluation error: undefined identifier `Hole` `` | 1 | [aemiformal.md](aemiformal.md) |
| fasttlc 0.7.0 | [danialhasan/fasttlc](https://github.com/danialhasan/fasttlc) | `-DTLA-Library=` in `fasttlc java ...` mode only | 150, `Cannot find source file for module ReactElements imported in module Spec.` | 150 | [fasttlc.md](fasttlc.md) |
| statehound 0.4.2 | [allthingssecurity/statehound](https://github.com/allthingssecurity/statehound) | `-I DIR` is accepted and forwarded, but the engine rejects it | 150, `Cannot find source file for module ReactElements imported in module Spec.` | 150 | [statehound.md](statehound.md) |
| apalache 0.63.0 | [apalache-mc/apalache](https://github.com/apalache-mc/apalache) | none; the spec's directory, then `$APALACHE_HOME/src/tla` | 0, `The outcome is: NoError` | 255 | [apalache.md](apalache.md) |
| bbcvc-tla-rs 0.3.0 | [bbcvc/tla-rs](https://github.com/bbcvc/tla-rs) | `--library DIR`, `-DTLA-Library=` | 0, `Model checking completed. No error has been found.` | 150 | [bbcvc-tla-rs.md](bbcvc-tla-rs.md) |
| diodor 0.2.2 | [enode/diodor](https://github.com/enode/diodor) | `--library DIR`, `-I DIR` | 0, `Model checking completed. No error has been found.` | 150 | [diodor.md](diodor.md) |
| dive 0.2.1 | [jeffreykentjr/dive](https://github.com/jeffreykentjr/dive) | `--library-path DIR` | 0, `Model checking completed. No error has been found.` | 150 | [dive.md](dive.md) |
| everystate 0.4.14 | [mattzcarey/everystate](https://github.com/mattzcarey/everystate) | `-DTLA-Library=DIR[:DIR...]` | 0, `Model checking completed. No error has been found.` | 150 | [everystate.md](everystate.md) |
| irontla 1.6.2 | [miolini/irontla](https://github.com/miolini/irontla) | `-TLA-Library DIR`, `TLA_LIBRARY` | 0, `Model checking completed. No error has been found.` | 150 | [irontla.md](irontla.md) |
| moon-tla 20261228-gcb194a4 | [Sam-Hui-dot/moon-tla](https://github.com/Sam-Hui-dot/moon-tla) | none; the spec's directory only | 0, `Status: No errors found (all invariants and properties satisfied)` | 255 | [moon-tla.md](moon-tla.md) |
| stla 1.37.0 | [vjeux/stlaplus](https://github.com/vjeux/stlaplus) | `-DTLA-Library=` | 0, `Model checking completed. No error has been found.` | 150 | [stla.md](stla.md) |
| taehoon-tla-rs 0.0.2 | [taehoon1lee/tla-rs](https://github.com/taehoon1lee/tla-rs) | `--lib DIR`, before the subcommand | 0, `Model checking completed. No error has been found.` | 150 | [taehoon-tla-rs.md](taehoon-tla-rs.md) |
| tla-lean 0.1.0 | [alok/tla-lean](https://github.com/alok/tla-lean) | `-I DIR`, `-DTLA-Library=` | 0, `Model checking completed. No error has been found.` | 150 | [tla-lean.md](tla-lean.md) |
| tla-mc 0.4.4 | [ddalton/tla-mc](https://github.com/ddalton/tla-mc) | `-lib DIR`, `TLAMC_LIB` | 0, `Model checking completed. No error has been found.` | 255 | [tla-mc.md](tla-mc.md) |
| tla-rs 0.24.12 | [fabracht/tla-rs](https://github.com/fabracht/tla-rs) | none; the spec's directory only | 0, `Model checking complete. No errors found.` | 1 | [tla-rs.md](tla-rs.md) |
| tla-ts 0.0.37 | [aidenybai/tla-ts](https://github.com/aidenybai/tla-ts) | `-DTLA-Library=` in the `java ... tlc2.TLC` form | 0, `Model checking completed. No error has been found.` | 150 | [tla-ts.md](tla-ts.md) |
| tlac 20261228-g32678ce | [sedited/tlac](https://github.com/sedited/tlac) | `TLA_LIBRARY` | 0, `Model checking completed. No error has been found.` | 255 | [tlac.md](tlac.md) |
| tlago 0.2.4 | [glycerine/tlago](https://github.com/glycerine/tlago) | `-I DIR`, and the `TLA-Library` property | 0, `Model checking completed. No error has been found.` | 150 | [tlago.md](tlago.md) |
| tlaplusplus 1.2.34 | [zoratu/tlaplusplus](https://github.com/zoratu/tlaplusplus) | `TLA_LIBRARY_PATH` | 0, `Model checking completed successfully!` | 1 | [tlaplusplus.md](tlaplusplus.md) |
| tlc 1.8.0-pre+26dcc43 | [tlaplus/tlaplus](https://github.com/tlaplus/tlaplus) | `-DTLA-Library=` | 0, `Model checking completed. No error has been found.` | 150 | [tlc.md](tlc.md) |
| tlc-rs 0.9.1 | [samuraisatoshi/tlc-rs](https://github.com/samuraisatoshi/tlc-rs) | `TLA_LIBRARY`, `-I`, `--lib`, `-DTLA-Library=` | 0, `Model checking completed. No error has been found.` | 150 | [tlc-rs.md](tlc-rs.md) |
| tlc-static 2026.12.24.195643 | [yashikota/tlc-static](https://github.com/yashikota/tlc-static) | TLC's `-DTLA-Library=` (per Manyan's notes) | 0, `Model checking completed. No error has been found.` | 150 | [tlc-static.md](tlc-static.md) |
| tlx 0.4.1 | [tlaplus-x/tlx](https://github.com/tlaplus-x/tlx) | `-I DIR`, `TLX_PATH` | 0, `Model checking completed. No error has been found.` | 150 | [tlx.md](tlx.md) |
| warpspec 0.4.0 | [praveenperera/warpspec](https://github.com/praveenperera/warpspec) | `--lib DIR` | 0, `Model checking completed. No error has been found.` | 150 | [warpspec.md](warpspec.md) |

## Skipped

None. All 24 repositories are not archived (checked with the GitHub API today), and all 24 are still listed in docs/backends.md on the branch.
