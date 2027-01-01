# CI survey of soasme/manyan, 2027-01-01

Read-only. No workflow, setting or run was changed. The guide gist (14e1ca2d909ba4bfd388e09a7a9b11fe) returned HTTP 403 in this session, because it lies outside the repositories the session may read. This report follows the scheduled prompt's instructions, not the guide's Part 7 layout, and the stack hints were not read.

## Verdict

A pull request waits on hosted runner queues, not on compute: the last job to finish spent a mean of 12.0 minutes queued, 45% of the PR's wall time, and ubuntu-latest jobs queued a median of 8.2 minutes and a p90 of 64.9. The cause is the number of hosted slots a PR asks for: sub-2-minute checks such as crossbuild, safec and ftlc each take a hosted slot, and crossbuild's 1.1-minute jobs queued a median of 23.7 minutes. The cheapest fix moves short jobs and the TLC spec job to the `do` runner, which `quick.yml` and `traces.yml` already use.

## Numbers

- API calls used: 580 of the 1,500 allowed (3 repo and issue reads, 19 run lists of 100, 558 job reads).
- Runs: the latest 100 completed runs of 19 workflows that run on pull requests or main, 2026-12-23 to 2027-01-01, 1,770 runs listed. Job timings cover the latest 30 completed runs of each workflow (558 runs), because each job read costs one call.
- PR view: 36 head shas that ran 3 or more workflows, 2026-12-31 to 2027-01-01. Wall time from the first run created to the last job completed: median 13.0 minutes, p90 35.6, max 174.7. Hosted job minutes per PR: median 20.7, p90 35.6.
- Queue (job created to job started, PR events, same 36 shas): ubuntu-latest n=284 median 8.2 min, p90 64.9. macos-latest n=27 median 3.8, p90 24.8. windows-latest n=21 median 0.8, p90 15.2. self-hosted n=52 median 0.0, p90 0.2.
- Last job to finish, by workflow, over the 36 shas: specs 12, tlasm-conformance 7, fuzz-tlasm 5, ftlc 3, traces 3, safec 3, crossbuild 2, deps 1.
- Too small: two days of PRs, so 36 shas. pairs has 18 runs, tlapsbench PR runs were all skipped or cancelled, and tlapsbench shard times rest on 5 runs. Treat the PR figures as indicative.

## Critical path, by job start and end times

| Workflow | PR job run time, median | PR job queue, median and p90 | Note |
|---|---|---|---|
| specs, tlc job | 21.8 min, n=18 | ubuntu-latest, 8.2 and 64.9 | Last to finish on 12 of 36 shas. Its step runs 1300 s. |
| lean, sem | 20.4 min, n=28 | ubuntu-latest | `make test-sem` is 1008 s. Lean proofs are a constraint. |
| tlasm-conformance, windows | 9.3 min, n=25 | windows-latest, 0.8 and 15.2 | Last to finish on 7 of 36 shas. |
| fuzz-tlasm | 4.7 min, n=24 | ubuntu-latest | Last to finish on 5 of 36 shas. |
| crossbuild, mingw and wasm | 1.2 and 0.9 min | 23.7 and 146.1, n=57 jobs | Queue is 20 times the run time. |
| ftlc, safec | 1.4 and 0.3 min | 0.1 and 4.0, and 0.1 and 8.4 | Short, and a slot each. |

## Repeats, from the workflow YAML

- `manyan` is built in each of specs.yml `manyan` job, specs.yml `tlc` job, quick.yml, lean.yml (fuzz step), tlasm-conformance.yml (three jobs), windows-tlasm.yml (two jobs), ftlc.yml, fuzz-tlasm.yml, crossbuild.yml and deps.yml. The Linux build time is not measured separately. The Windows build is 204 s and 220 s, in two workflows on the same PR.
- Cygwin install on Windows: tlasm-conformance 82 s and windows-tlasm 84 s, both on any PR that touches manyan-cli.c.
- TLC jar and CommunityModules: cached by `.github/actions/tla-tools`, used in specs and lean. No repeat cost found.
- Lean toolchain: lean.yml installs it once per run (lean-action 154 s). tlapsbench.yml installs it in every shard, as issue 1146 records. Not sized here.
- JDK: setup-java in specs.yml `tlc` only. Rust, Node and Python: no repeat found.
- Test suites in more than one place: the tlasm suite runs in windows-tlasm.yml, tlasm-conformance.yml and deps.yml, and fuzz-tlasm runs in fuzz-tlasm.yml on PRs and in gates.yml on gates branches. The spec suite runs in quick.yml on `do` and in specs.yml on hosted runners for PRs that touch specs/.
- Already done: paths filters and per-PR cancellation exist on every PR workflow, so issue 1649's first two asks are in place. ftlc.yml and fuzztla.yml still use `paths: ["**", ...]`, so any non-docs change starts them.

## Projects

Ranked by waiting time saved on PRs. Every row edits `.github/workflows`, so a cloud run cannot push it and the owner's chief of staff applies it locally.

| # | Project | Touches workflows | Estimated saving on PRs |
|---|---|---|---|
| 1 | Run `make test-specs-tlc` on `do` for same-repo PRs, as quick.yml does | yes, specs.yml | Removes the last job on 12 of 36 shas from the hosted queue: up to 8.2 min median, 64.9 p90, plus 27.7 hosted minutes per run. TLC's speed on `do` is not measured. |
| 2 | Run crossbuild, safec and ftlc on `do`, or fold them into quick.yml's job | yes, crossbuild.yml, safec.yml, ftlc.yml | crossbuild PRs wait 23.7 min median, 146 p90, for 1.1 min of work. Frees 4 hosted slots per PR. Adds about 3 min to `do`. |
| 3 | One Windows job for tlasm-conformance and windows-tlasm | yes, both files | Removes one Cygwin install and one build per PR: about 5 hosted Windows minutes and one slot. Wall saving is the Windows queue, 0.8 min median, 15.2 p90. |
| 4 | Run fuzz-tlasm's 60 s libFuzzer on `do` for same-repo PRs | yes, fuzz-tlasm.yml | Last on 5 of 36 shas. Up to 8.2 min median queue, 4.8 hosted minutes per run. |
| 5 | Narrow ftlc.yml and fuzztla.yml `paths` from `**` | yes | Not sized: fuzztla PR runs are limited to next-* branches, and ftlc costs 1.4 hosted minutes per run. |

The first three projects by saving are rows 1, 2 and 3. Each needs a check of `do`'s load first, since `do` is one box and gates.yml also uses it.

## Constraints kept

The hosted cap, the `do` runner, the spec first and TLA+ design spec jobs, safe-c, fuzz and mutants, the Lean proofs in lean.yml and the bench.yml setup are unchanged in every row above. No project changes what bench.yml measures. Step 5 of the guide was not done.
