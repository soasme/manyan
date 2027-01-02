Unreleased:

2027-01-03 0.40.4:

POSTLINE

Fixed:

- `-jit` no longer crashes under SYMMETRY when the first state it fingerprints comes before the first record of a variable (Percolator's Test1), and gives the default engine's counts there; a permuted layout no longer answers with another permutation's kept hash; and an `EXCEPT` that sets a sequence's cell to an operator without arguments is lowered without a crash (#2178, #2175, #2176).
- `-jit` keeps far less memory: MCSequential, killed at 13.3 GB before, peaks at 1.2 GB (Massif), and SYMMETRY of many values no longer reserves gigabytes of hash tables (#2183, #2177, #2179). `tests/jit_memory.py` runs it under `ulimit -v`.
- A variable left unassigned under a `VIEW` is reported as TLC does, in checking, simulation and a spec without a next state, instead of read as a null value (#2182, #2172).
- `-symbolic` refuses a model where a behavior leaves 64-bit integers, naming the value, where it answered as if it had not (#2170). It is slower on some models (MC_ERC20, 68 to 100 s) and refuses a deadlock within 64 bits when another behavior overflows; a follow-up scopes the refusal.

Changed:

- `-jit` fingerprints a state under SYMMETRY in one walk of its words for every permutation (#2173), and stores and loads a state's leaves without a call each (#2171).
- Workers read a state through the search's cache of shared values, as a single process does, instead of decoding each value again (#2166).
- `Apalache` and `Variants` are standard modules in explicit-state checking; a module of that name beside the spec still wins (#2165).
- `ev_call` keeps #843's TLCEval case out of line (#2161, part of #2121).
- `make bench` measures `-jit` beside the default engine, and checks that both find the same counts (#2186).

Also: design specs and measures of what Quint's `verify` and `run` need from Manyan and how they route through `-backend` (#2159, #2160). #2162, a slow `expr_level` on shared IR that fuzz-ir found in 0.40.3, is not fixed in this release.

2027-01-02 0.40.3:

Manyan 0.40.3: -jit checks the partition model in 1.9 billion instructions, down from 8.0, by keeping sets of sets as bit sets. The default engine takes 3.3 and is unchanged. Install: https://manyan.julin.ai/install.sh

Changed:

- `-jit` writes `S \cup {...}` and `S \ {...}` of a variable that is a set of sets as bits, keeps the packed words of values up to 2048 bits, and runs `\E` and `\A` over `S \ T` as S tested against T's bits. Instructions (cachegrind, `-workers 1`, `MANYAN_COMP_WAIT=1`): partition 8.0 to 1.9 billion, where the default engine takes 3.3; closure with `MANYAN_COMP_WAIT=0` 9.2 to 6.1, where it takes 6.7. The other bench specs are unchanged, and so are the state counts (#2148, #2135).
- Also: the roadmap names native CTL support as considered, with its scope and open questions (#2151, #2150).

2027-01-02 0.40.2:

Manyan 0.40.2 checks Raft models with a VIEW and a SYMMETRY in a sixth of the instructions, with the same states, and -jit no longer repacks a state per action. It fixes ENABLED through INSTANCE, -nowarning and -coordinator's memory. Install: https://manyan.julin.ai/install.sh

Added:

- `-jit-check` runs `-jit`'s generated code and the engine's own evaluation on every state and stops at the first difference, naming the action, the state and both results (exit 255). A test tool, 1.4 to 3.6 times `-jit`'s instructions (#2120).

Changed:

- Under a VIEW and a SYMMETRY, the least permutation of a state is found by permuting a variable only when a comparison reaches it, and a state made again is not fingerprinted again. Instructions (cachegrind, `-workers 1`), against 0.40.1: PullRaft, PullRaftVariant2, RaftFsync and Raft take 14% to 16%, and RaftWithReconfigJointConsensus 7%. Raft checks in 2.0 seconds where it took 9.7. The state counts are unchanged (#2127).
- `-jit` decodes a state that its layouts cannot pack once, not once for each action, and stops lowering when they fit almost no state: 3.4 to 4.8 times fewer instructions (cachegrind, `-workers 1`) on counters, symmetry, queue and mutex with `MANYAN_COMP_WAIT=1`, where `-jit` took more than the default engine (#2141, #2135).
- A LET name or an argument that cannot print, set a register or draw keeps its value where the state being generated changes, as #843 evaluated it again: 1.5% to 3.1% fewer instructions (cachegrind, `-workers 1`) on symmetry, recursion, mutex, counters, marks and walk (#2137, #2121).

Fixed:

- `ENABLED` through an `INSTANCE` whose substitution primes its argument is true where TLC is: a primed parameter is its argument primed. Manyan said false, and failed an invariant TLC holds (#2134, #2107).
- With `-nowarning`, the initial states and the arguments of an action are evaluated as TLC evaluates them with it, so the states generated and an error's nested positions match TLC's (#2136, #2108).
- `-coordinator` stores the states workers send with their values interned, as one process does, and frees what it has merged: on a VIEW and SYMMETRY model it peaked at 22.5 MB, as one process does, where it took 1490 MB. A checkpoint it writes is recovered with or without `-coordinator`, and a batch holds 256 states (#2139, #2104).
- Also: tests/recover_runner.py prints each case's time as it ends (#2133), tests/distributed.py takes a user's own port locks (#2145), docs/jit-profile.md (#2124), and CI's setup-python and cygwin-install-action, and the crate's sha2 0.11 (#2128, #2129, #2130).

2027-01-02 0.40.1:

Manyan 0.40.1 checks a spec with a VIEW and a SYMMETRY up to 5.6 times faster: Raft models take two fifths to a fifth of the CPU they did, with the same states. -jit hashes a small nested value once. Install: https://manyan.julin.ai/install.sh

Changed:

- Under a VIEW and a SYMMETRY, finding a state's least permutation permutes only what holds a model value, stops at the first variable that is greater than the least so far, and keeps what it made for the states of one expansion. In CPU seconds, before and after: RaftWithReconfigJointConsensus 61.4 and 11.0, RaftFsync 15.1 and 5.9, PullRaftVariant2 12.5 and 4.1, PullRaft 8.9 and 3.1, Raft 8.7 and 3.5. The state counts are unchanged (#2103).
- `-jit` keeps the hash of each value of at most 16 bits by its bits, so a changed variable is hashed from its slots' kept hashes: 7.2% fewer instructions on PaxosCommit and 11.4% fewer on MCKVSSafetySmall (#2070).

2027-01-01 0.40.0:

Manyan 0.40.0 brings -jit, still opt-in: actions, invariants and Init lowered to packed states and compiled C, with the same answers as the default engine. The default engine is unchanged, and checks set operations faster. Install: https://manyan.julin.ai/install.sh

Added:

- `-jit` (`-comp` is its alias) lowers actions, invariants and `Init` to packed states and C code: a variable's layout is inferred from the states found, constants are folded, shared functions are compiled once, and `Init`'s states are counted and checked as packed words. What it cannot lower is evaluated as before. It is opt-in, and a check without it runs as in 0.39.3. On the arena it is still slower than tiger-tla; that gap is tracked in #1645 (#2090).

Changed:

- `S \cap T` and `S \ T` of an enumerated set take fewer instructions (`partition` 3.4% fewer than in 0.39.0), winning back what 0.39.1's TLC-style report of an error in them cost (#2089, #2072).

2027-01-01 0.39.3:

Manyan 0.39.3 gives installed tlasm packages to TLC and 10 more checkers from any directory, and its npm package checks with the tlasm_modules of the project above it. Install: https://manyan.julin.ai/install.sh

Fixed:

- `-backend` runs TLC, stla, tlac and tlc-static in the spec's directory when the spec is named with one (`-backend tlc proj/Spec`), with its file options made absolute, so a project's `tlasm_modules/` is found from any directory; it exited 150 from the directory above. Eight more checkers get `tlasm_modules/` through their own library path; the table is in `docs/backends.md` (#2086, #2075, #2076).
- `@soasme/manyan` finds `tlasm.json` and `tlasm_modules/` above the current directory, as the native build does, so a spec below a project's top that `EXTENDS` an installed module checks instead of exiting 150. `-add`, `-remove`, `-lock`, `-sync` and `-test` need git, which WebAssembly cannot run: the package refuses them with exit 255 and names the native build, where it used to say `unrecognized option` (#2079, #2077).
- Also: tlasm conformance cases and the tlasm format's wording (#2059, #1800, #1801, #1805), and the roadmap (#2060).

2027-01-01 0.39.2:

Manyan 0.39.2 makes tlasm -sync all or nothing: a failed sync leaves the lock, the manifest and tlasm_modules as they were, and the next one cleans up after a killed one. Install: https://manyan.julin.ai/install.sh

Fixed:

- `-sync` stages the lock and the manifest with the modules, and keeps what it replaces until every change is made, so a failed write leaves everything as it was (#1825, #1654). The next sync removes what a killed one left (#1664). `-sync -frozen` refuses a lock with no package where `tlasm.json` requires some (#1675).

2027-01-01 0.39.1:

Manyan 0.39.1 checks liveness with -workers 4 in about one worker's memory, and faster. tlasm -sync installs pinned backends, and -backend says more when it can't install. -continue, -simulate and -coverage report errors as TLC does. Install: https://manyan.julin.ai/install.sh

Changed:

- A liveness check with `-workers 4` takes about the memory of one worker's: CoffeeCan3000Beans checks in 2.5 GB, where it was killed at 8 GB (#2020, #2009).
- A liveness check is faster: a state atom answered from its cache no longer decodes its state, and `ENABLED` in fairness or a property is answered from the steps the search recorded where they can say (CoffeeCan1000Beans 10.07 s to 6.83 s; 73 arena models with properties 39.4 s to 35.9 s of CPU) (#2013, #2036).
- `tlasm -sync` installs the project's pinned backends, each by its hash for this system, before it writes `tlasm.lock` or `tlasm_modules/`; `-sync -locked` installs the lock's (#1983, #1931).
- `-backend` gives the project's `tlasm_modules/` to every checker that has a library path, not to TLC only, and says so for the others; the table is in `docs/backends.md` (#2017, #2004).
- `-strict` reports a constant-level invariant that is `FALSE` as violated by the initial state (exit 12), as manyan-sem does; without `-strict` it is refused as TLC refuses it (#1863, #1248).

Fixed:

- `-backend` on a version with no build for this system says which systems it has builds for, and on a version in the registry's `skipped` list says why it is not available (#1997, #1986, #2022, #1998).
- `-backend` passes `Spec.tla` for a bare module name `Spec` to a checker with no option table, when that file exists (#2001, #1996).
- `-continue` reports a next-state error as often as TLC with a temporal property, again when a POSTCONDITION cannot be resolved on a deadlocked state (exit 255), and no longer repeats an `ACTION_CONSTRAINT`'s error for a step that has both (#2031, #2015, #2042, #2026, #2044, #2028).
- `-simulate` evaluates the `VIEW` of each state of a behavior it prints, so a view error replaces the verdict, and reports a property's error rather than the fairness's when both fail, as TLC (#2040, #2024, #2041, #2025).
- `-coverage` exits 255 on an evaluation error, as TLC and plain Manyan, not 75 (#2039, #2016).
- After an error in `Init`, the positions listed for `[f EXCEPT !.a = @]` match TLC's (#2030, #223), and `S \cap T` and `S \ T` that TLC cannot fingerprint get TLC's report and its stack (#2037, #1255).
- Also: tests and CI (a macOS race in `tests/signals.py`).

2027-01-01 0.39.0:

Manyan 0.39.0 installs checkers from backend registries a project names, private ones too, and keeps -fpstop's fingerprints in less memory. tlasm refuses malformed locks; -coverage and POSTCONDITIONs match TLC. Install: https://manyan.julin.ai/install.sh

Added:

- `-backend` installs from backend registries: `registry` or `registries` in `tlasm.json`, `MANYAN_BACKENDS_REGISTRY` and `-backend-registry`. A private registry's password comes from `MANYAN_BACKENDS_AUTH_<HOST>`, `~/.netrc` or `~/.config/manyan/backends-auth` (refused if others can read it), and is sent only to that registry's host over https. `-backend-pin` records the registry in `tlasm.lock`, and `-lock` and `-sync` keep it. See `docs/backend-registry.md` (#1947, #1898).
- `-backend` reads `registry.json`: a pin's SHA-256 picks the build, and without one Manyan's own build comes before an upstream's. An upstream's `tar.gz` or bare binary installs the program its entry names (#1930, #1756).
- A registry entry can require a program's version, as `node>=22`; a lower one is refused before anything is downloaded (#2002, #1999).
- `-backend-list -all` lists every version with a build for this system, newest first, and marks the installed ones (#1894, #1873).
- `-backend`, `-backend-install` and `-backend-pin` say when a build exits 0 even on a violation, so its verdict is read from its output (#1981, #1975).
- `docs/tlasm-for-checkers.md`, a guide for checker authors who adopt tlasm, and `tests/tlasm-conformance`, a suite other tlasm clients can run (#2006, #2005, #1792, #1786, #1809, #2008, #1810).

Changed:

- `-fpstop` keeps each fingerprint as its quotient and its distance from the home slot: 8.75 bytes a state from about 1.7M states and 7.5 bytes from about 430M, where it took 10. No fingerprint is lost (#1778).
- `-strict` checks `-validateTrace` without the configuration's `SYMMETRY`, under which a behavior of the specification could be rejected; the default is unchanged, as TLC (#1921, #1908).
- `-partitions`: a partition sends its steps' warnings with its level's results, so a state whose steps warn is no longer expanded again by the coordinator alone (a model that warns at each step, 2.15 s to 0.014 s) (#2019, #1950).

Fixed:

- tlasm refuses a lock entry whose `hash`, `commit`, `tag`, `version` or `files` is malformed, a bad `modules` or `files` list in any package, a member named twice in one object, more than 64 nested arrays and objects, and `"tlasm"` written as `1.0` (#1826, #1794, #1797, #1804).
- tlasm keeps the members it does not know when `-add` or a rewrite of `tlasm.lock` replaces an entry (#1827, #1798).
- A sync whose `tlasm_modules/.tlasm-installed` cannot be written ends 0 with one warning, instead of failing (#1859, #1858).
- After a violation with POSTCONDITIONs, steps from a drawn initial state are no longer replayed, so `-coverage` and `Print` count each step once, as TLC (#1891, #1850).
- `-coverage` charges an operator's primed argument once, as TLC, not once for each use (#1866, #1851).
- Also: tests, CI and docs (#2007, #1802, #1803, #1806, #1808, #2043, #1838, #2048, #2047).

2026-12-31 0.38.4:

Manyan 0.38.4 reports an invariant or a deadlock before an early liveness violation, as TLC does, and parses faster. It fixes memory use in filters, -result after a signal, lazy functions and -partitions by host name. Install: https://manyan.julin.ai/install.sh

Changed:

- A temporal property's violation found by the check at 1024 states is now reported at 8192 states, so an invariant or a deadlock that fails before it is reported instead, as TLC does. A finite counterexample to a property is still reported where it is found, and a checkpoint keeps a violation that is waiting to be reported. `-lncheck final` still checks only at the end (#1993, #1989).
- Without `-strict`, `EXCEPT` on `<<>>` with an index that is not an integer fails, as in TLC; it was let through as for the empty function. A stored empty function now keeps its kind instead of becoming `<<>>`. `-strict` gives the old answer (#1887, #1874).
- Parsing is faster: a small model checks in less than half the instructions it took (HourClock 8.8M to 3.8M) (#1906).
- `@@` no longer searches for each pair after sorting, so a model that uses it takes about 12% fewer instructions (`two_phase`); it had slowed in 0.36.2 (#1872, #1865).

Fixed:

- A state-level definition used inside a filter no longer keeps what each element's test made, so a model such as MCInnerSerial checks in 40 MB, where it ran out of memory after several GB (#1980, #1977).
- `-result` no longer leaves an empty file: it is written with the counts so far after `SIGINT`, `SIGTERM` and `SIGHUP`, and is absent where a command is refused. The process still ends by the signal, and prints nothing more, as TLC. Libraries can stop a check with the new `manyan_interrupt`; the Python package takes an absent file as no result (#1932, #1922).
- A filtered record set or product as a function's domain runs its filter once per element, as in TLC (#1890, #1870). A constant function over such a domain keeps its table once computed, so the filter is not run again at each hash or print, and applying it outside its domain after that gives TLC's `Attempted to apply function` message (#1918, #1888).
- Selecting a field of a function written `[x \in S |-> e]`, as in `Mk(n)["s"]`, works as in TLC instead of failing with "select field from a non-record value"; over an infinite domain it gives TLC's error (#1886, #1871).
- `-partitions`: in the Linux release, the partitions of a search joined by host name now link to each other instead of passing successors through the coordinator (#1854, #1823). Without `-coordinator` it is refused with `-simulate` and `-symbolic` too, instead of being ignored (#1869, #1747).
- Also: tests, CI, benchmark gates, design specs and docs (#1411, #1443, #1628, #1843, #1844, #1868, #1946, #1956, #1959, #1962, #1964, #1973, #1987, #1991).

2026-12-31 0.38.3:

Manyan 0.38.3 checks liveness early in the search, so a violation in a slow model is found early. It fixes a Node 24 crash in the npm library and Windows timing, and matches TLC in more -coverage, -continue, -partitions and tlasm cases. Install: https://manyan.julin.ai/install.sh

Security:

- A tlasm package whose `.gitattributes` is a link out of the tree (to `/dev/zero`, say) is refused also where `tar` unpacks it; before, `tlasm` read it until memory ran out (#1698).

Changed:

- A liveness property is now also checked once during the search, at 1024 expanded states, so a violation in a slow model is found long before the whole search ends; later checks are from 2^20 states, as before (#1307, #1963). `-lncheck final` checks only at the end.
- A model that violates a liveness property and later an invariant or a deadlock now reports the property (exit 13). A violation may be reported at fewer distinct states than TLC reports, or before a deadlock TLC finds first, because the first check runs at 1024 states; the count is the same every run, and `-lncheck final` matches TLC. A property that reads `TLCGet`, calls `TLCSet`, prints or draws a random value is still checked only at the end (#1428, #1735).
- As TLC, states that differ only above the low byte of a string's characters are now one state, so an invariant false only in the other now passes; `-strict` keeps them apart (#1429).
- Bad command lines are refused as TLC refuses them: its message, its usage line, exit 1 (was 255). This covers an unknown option, an option lacking its value, no input file, a second input file (which Manyan checked in place of the first) and bad values of TLC's options (#1317).
- `tlasm -sync` no longer removes a `.tla` file the lock does not list. It removes only what it can show it installed, recorded in the new `tlasm_modules/.tlasm-installed` or listed by the old lock with its package's hash unchanged; anything else stays, with a warning (#1727).
- `tlasm` `-add`, `-remove`, `-lock`, `-sync` and `-backend-pin` lock the project's directory, so a second command on the same project waits instead of losing a dependency (#1789).
- Release builds bundle zlib 1.4 (from 1.3.2) (#1623).

Fixed:

- npm library `@soasme/manyan`: on Node 24 it could crash (segfault) in its worker threads, from Node 24's V8 bug nodejs/node#66366. It now turns off V8's WebAssembly code GC on Node 24, for the whole process; `MANYAN_WASM_CODE_GC=1` keeps it on. The CLI package `@soasme/manyan-cli` (a native binary) was not affected (#1942, #1896).
- Native Windows: `CLOCK_MONOTONIC` now comes from the performance counter, so `-checkpoint`, `-recover` and `-timeout` time by a clock finer than 15.6 ms (#1920, #1895).
- `-coverage` under `ENABLED`, as in `[]((~ENABLED Next) => P)`, counts a conjunct each time it is evaluated and prints an assignment TLC takes in every tree that reaches it, as TLC does (#1751, #1836).
- `-coverage` counts and lines match TLC in more cases: a lazy function's body, not its domain; sets written out, stopped part way or stored in a state; `A \cdot B`; `[]P`; recursive calls in `Init`; actions through a parametrized `INSTANCE`; `x' = e` only where TLC takes it for an assignment; split `LET`s, a passed operator's arguments, and an `INSTANCE`'s substitutes counted once a state (#1417, #1629, #1743, #1764, #1772, #1780).
- `TLCEval` keeps a value only where TLC's context binds nothing, so a violation it hid is now reported; `-strict` computes it each time (#1755). `TLCEval`, a field of a function over an infinite set, and `AreConnectedIn` over mixed kinds report TLC's errors (#1740).
- A set filter over a record set or a cartesian product goes element by element, as TLC, so one larger than a set may hold no longer fails (#1332).
- `POSTCONDITION`: a constant one that fails after a simulation's error exits 151, and `TLCSet("exit", v)` and `TLCSet("pause", FALSE)` count as constants, as TLC (#1625).
- A model that marks what it has run with `TLCSet` checks at about 0.36.1's speed again (#1762).
- Linux releases: 0.38.0 had lost the fingerprint set's prefetches, and GCC builds never had their profile-guided optimization; both are back. Liveness finds a decoded state in one step again (#1633, #1637).
- With `-continue`, the violations and errors after a behavior fails to print or a step fails to evaluate are reported again, and in TLC's order (#1717, #1718, #1719). With `ALIAS` and a `VIEW` that fails on a successor, the state is printed as TLC prints it (#1642, #1716).
- Under `VIEW` or `SYMMETRY`, a temporal property violated before an evaluation error is reported, as TLC does (#1705).
- With `-workers` 2 or more, a register that only an invariant sets is split among the workers under `SYMMETRY` and a `VIEW` too, as TLC's (#1638).
- `-recover` checks liveness at the same points as an uninterrupted run and reports the same counts (#1701), and takes a `_POSSIBLE` model's checkpoint under `-coverage` (#1646).
- Workers forked by a liveness check in the middle of the search are stopped when it ends, so they no longer hold memory (#1702).
- `IOSerialize` to a path that cannot be written fails with a message instead of dying by SIGPIPE; a write past `ulimit -f` fails and is reported; `Serialize` names Java's exception as TLC does (#1703).
- A cancel stops a check waiting at `TLCSet("pause")`, also from a signal handler, and in a library host that handles signals a check no longer hangs when a worker dies (#1706, #1745). In Python, Ctrl-C cancels `manyan.check` also where another thread gets the signal (#1731).
- `-partitions`: states are shared evenly under `SYMMETRY` (#1707); the fingerprint collision estimates are right under it and `-fpwidth`, and a check `-timeout` or `-memory` stops counts the partitions' states (#1730); rebuilding an error's behavior no longer prints twice (#1733); a worker waiting on a hung partition ends with the coordinator (#1769).
- `-coordinator` no longer hangs under `-fpstop` or when every worker that joins refuses the check (#1752). `-join 127.1:PORT` and `-join 0x7f000001:PORT` connect in the Linux release, and a port outside 1 to 65535 is refused at once instead of retried for a minute (#1829).
- `-fpstop`: a small `-fpmem` works, `-recover` reports the checkpoint's counts, a stop with a violated property writes its checkpoint (#1759), and the state projection is given only once the levels have fallen further off, so it is less often wrong (#1770).
- `-dumpTrace` given twice for one format writes the last file, as TLC, instead of exit 255 (#1298). The stuttering warning places a `Spec` got through `INSTANCE` at the `INSTANCE` (#1304). An action label prints a standard operator argument as TLC does (#1761).
- `-workers` and `-stack` values past 32 bits are refused (#1766).
- tlasm: a file renamed only in case is there after one sync on macOS and Windows (#1729); a failed read is an error, not the end of a file or of git's output, so `-sync` no longer installs an empty module (#1813); a tar that stops before its end, an archive that is not gzipped, or a package with a `filter=` attribute is read through git instead (#1814, #1817, #1818); a directory named with `#`, `?` or `%` is read through git (#1816); a failed rename leaves no temporary file (#1815); a tag holding any white space is refused (#1819); a required tag need not be the version tag that satisfies the ranges, and the lock prefers the `v` spelling of a version tag (#1820); `tlasm.json` keeps a NUL or a lone surrogate in a key or value when rewritten, and a manifest or lockfile with a NUL byte is refused (#1765); `-test` frees each model's output, so a long run holds little memory (#1643).
- `-backend` no longer needs `tar`, `chmod` or `rm` on `PATH` in release builds, so the Python, npm and Rust packages install checkers without them (#1715, #1754). `-backend-pin NAME` pins the latest release's version and never replaces a pinned hash (#1779). `manyan_tlasm_root` no longer leaks what it reads (#1822).
- `make install` also installs the `manyan` command (#1630).
- Also: design specs, tests, CI, benchmark gates and docs (#1511, #1591, #1626, #1627, #1668, #1704, #1708, #1710, #1711, #1734, #1737, #1739, #1741, #1742, #1749, #1757, #1773, #1774, #1777, #1781, #1791, #1834, #1835, #1837, #1852, #1856, #1892, #1893, #1900, #1901, #1903, #1907, #1910, #1923, #1924, #1925, #1927, #1929, #1933, #1934, #1943, #1958).

2026-12-30 0.38.2:

Manyan 0.38.2 is a security fix: a malicious tlasm package or -backend archive could leave a symlink pointing outside the directory it was unpacked into, and tlasm now refuses links in or at tlasm_modules everywhere. Please update. Install: https://manyan.julin.ai/install.sh

Security:

- A malicious tlasm package or `-backend` archive could leave a symbolic link pointing outside the directory it was unpacked into; release builds of 0.38.0 and 0.38.1 are affected. Such entries are now refused, a refused archive's links are removed, and `tlasm` no longer reads a `.gitattributes` that is a link (#1699).
- `tlasm` reads, writes and removes nothing through a link in or at `tlasm_modules`: it refuses links inside it and a `tlasm_modules` link that leads out of the project, and works through directory descriptors opened with `O_NOFOLLOW`, so no link planted between a check and its use is followed. 0.38.1 refused only a `tlasm_modules` that was not a directory. A workspace member that is a link leading outside the root is now refused (#1653, #1726).

2026-12-29 0.38.1:

Manyan 0.38.1 is a security fix: tlasm -sync no longer follows a symlinked tlasm_modules, which in a cloned repository could delete or overwrite files outside the project, such as ~/.profile. Please update. Install: https://manyan.julin.ai/install.sh

Security:

- tlasm refuses a tlasm_modules that is not a directory, such as a
  symbolic link. Before, -sync followed one and could delete or overwrite
  files outside the project, so running it in a cloned repository was
  unsafe; 0.36.7 to 0.38.0 are affected (#1653).

2026-12-29 0.38.0:

Manyan 0.38.0: the checker is now a library and a separate command. New: -fpstop runs as far as RAM holds and resumes later, -partitions spreads states over -join workers, -fpwidth widens fingerprints; tlasm fetches GitHub and GitLab without git. Install: https://manyan.julin.ai/install.sh

The library and the command:

- manyan.c is the library and manyan-cli.c the command: the options,
  tlasm and -backend live in the command, and libmanyan never links
  what only the command needs (#1540, #1435).
- The command links libcurl and libarchive on every platform, so tlasm
  and -backend download and unpack in process; only git, for hosts
  other than github.com and gitlab.com, is still run (#1541). libssh2
  is left out: an ssh source uses the system's ssh.
- tlasm is written in C in the command. It reads packages from
  github.com and gitlab.com over https, refs and archives, with no git
  (#1542), and keeps a model apart from its package's modules (#1590).
- tlasm workspaces: one lock for several packages; a broken lock
  removes nothing in a workspace either (#251, #1508).
- On Linux the release looks up -join's host with c-ares, where the
  static glibc's NSS crashed it on some distributions (#1576).

New:

- -fpstop keeps the fingerprints alone in memory, 10 bytes a state,
  and stops where the set would go to file, instead of slowing down.
  It projects the final state count from the levels, writes a
  checkpoint before the set fills so a run resumes with a larger one,
  keeps to the budget with workers, and on Linux numbers states past
  2^31 (#943, #1149).
- -partitions keeps the states and their fingerprints on the workers of
  -coordinator and -join, links the partitions to each other, and
  checks SYMMETRY; the manual says where a liveness model should go
  (#946).
- -fpwidth 96 or 128: wider fingerprints (#944). At the end of a run
  Manyan reports the fingerprint collision estimates, as TLC does
  (#945).
- -backend-pin hashes every system, finds a version by versions.json,
  and warns of an incomplete pin (#951).
- On Linux, a check without -memory stops at the machine's or the
  cgroup's memory, with exit 125, instead of being killed.

Fixes:

- With -workers, a worker that dies holding a claim others wait on ends
  the check, instead of a hang (#1474). -coordinator drops a peer that
  answers a batch it was not given (#1475). Waits for what a dead
  process left half made end.
- An output that cannot be written, as on a full disk, is reported, and
  a check that passed then exits 1; before, 13 of 15 outputs were lost
  silently (#1592).
- Nested modules, a deep state value and a deep type annotation end
  with StackOverflowError, as in TLC, not with a segmentation fault
  (#1595).
- A declared constant of no arguments given rows in the configuration
  is its table, not a crash (#1581).
- A property [](I!N) is reported by the name I!N, as TLC does, and a
  property through an instance that takes parameters keeps its own
  name (#1561).
- Under a VIEW, a trace step takes its action from the rebuilt state,
  as TLC does (#1563).
- A function @@ made is printed as written until it is compared, as TLC
  sorts it then (#1516). Three membership and EXCEPT errors, and
  replaying Init past a value that cannot be fingerprinted, are worded
  and handled as TLC does.
- A Java override (.class) beside a module is not run: Manyan says so,
  and checks the module's TLA+ definitions (#1550).
- -coverage splits a list or IF never evaluated, as TLC does (#1577);
  -coverage -simulate does not count the step a check stopped (#1077).
  -recover keeps the tableau graphs coverage and Print count by
  (#1476). An error in a level counts the workers' part of it (#1469).
- The library's manyan_cancel acts only on the check running: nothing
  with none, and not lost as one starts (#1479, #1480). Decoded states
  hash their slots, so ranges of states do not run together.
- macOS: chmod gets its -- before the mode, as BSD chmod needs (#592).

Packaging:

- New: the npm package @soasme/manyan-cli carries every platform's
  release binary behind a manyan command, and the crate manyan-cli
  installs the release binary with cargo install. The Python, npm
  (@soasme/manyan) and Rust (manyan) packages are as before (#1545).
- Every release archive carries THIRD-PARTY-NOTICES for what is linked
  in, and the Windows zip and wheels cygwin1.dll's licence and source.

Not yet:

- manyan-cli.c does not pass the safe-C check: the gate still runs on a
  stand-in file (#1603, 0.38.1).
- No -fpstop run past 2^31 states has been made, and the projection's
  accuracy is not yet tested (#943, 0.38.1).
- The bindings still need curl and tar to install -backend checkers
  (#1013), and the pinned library versions are not yet watched (#1572).

Known issues:

- The model checker is slower than 0.37.7: on bench/, the median model by
  about 4% with 1 worker and 6% with 4, at worst 10%. It comes in small
  steps with the fixes of this release, not with the split or -fpstop;
  0.38.1 looks for it (#1621).
- With -coverage, on a run that ends in an evaluation error, a
  comparison TLC counts twice is counted once (#1609).
- zlib 1.3.2 (CVE-2026-85091, gzwrite): the affected code isn't in
  Manyan's binaries; 0.38.1 moves to 1.4 (#1607).

2026-12-29 0.37.7:

Manyan 0.37.7: the Windows zip and wheels start again on a machine without Cygwin. Since 0.36.0 they needed Cygwin's libgcc DLL on PATH and failed to start without it; that runtime is now built into manyan.exe. Install: https://manyan.julin.ai/install.sh

Fix:

- The Windows release (the zip and the win_amd64 and win_arm64 wheels)
  imported cyggcc_s-seh-1.dll, which it did not ship, so on a machine
  without Cygwin manyan.exe did not start. It now links libgcc
  statically. release.yml checks that every DLL the files import is in
  the zip or in Windows itself, and runs the zip and the wheels with
  only System32 on PATH (#1569).

2026-12-29 0.37.6:

Manyan 0.37.6: a soundness fix. Under a VIEW, an error in a fairness action on a successor that has the view of a state already found is now reported, as TLC does; before, the check could pass. Install: https://manyan.julin.ai/install.sh

Soundness fix:

- Under a VIEW, TLC takes each fairness action on the successors as
  generated; Manyan took it on the states kept for them, so an error on
  a successor with the same view but other values was missed and the
  check passed. Manyan now reports it as TLC does: the nested-expression
  positions and, for a value it cannot fingerprint, the fingerprint
  block with exit 75; where the failing value is the subscript tuple,
  the behavior only, with exit 255 (#1535).

2026-12-28 0.37.5:

Manyan 0.37.5: with -workers 2 or more, a register only an invariant sets is now split per worker as TLC does, so TLCGet answers match TLC's. The answer can vary run to run, as in TLC; -strict keeps the old one. Install: https://manyan.julin.ai/install.sh

Soundness fix, and a change of the default answer under -workers:

- With -workers 2 or more, a register only a successor's invariant sets
  is counted per worker, as TLC does: TLCGet in a postcondition reads
  worker 0's share, and TLCGet("all") has each worker's. Before, Manyan
  counted it once for all workers, so a postcondition over it could
  pass where TLC fails. The split depends on the scheduling, so the
  answer can change from run to run, as TLC's does. -strict (or
  -workers 1) keeps the old answer, the same every run (#1488).

2026-12-28 0.37.4:

Manyan 0.37.4: -coverage matches TLC in 7 more cases, -timeout and cancel are honoured during TLCSet("pause"), -join workers exit cleanly, and tlasm no longer deletes installed modules on a broken lock. Install: https://manyan.julin.ai/install.sh

- tlasm: a lock with no package for a module it requires no longer
  removes the modules installed; it fails instead (#1508).
- -coverage counts as TLC: an operator's argument when it is used
  (#1425); the _POSSIBLE blocks, and under higher-order operators
  (#1403); head actions through INSTANCE (#1446); an instance's Init
  taken through a definition (#1454); a property substitute's unprimed
  reads once an evaluation (#1418), and once an application of a nested
  instance (#1456).
- -timeout, -memory and manyan_cancel are kept while TLCSet("pause")
  waits for enter (#1472).
- -coordinator waits for its workers to close, so a -join worker learns
  the check ended and exits 0 (#1470).
- A check ended by SIGPIPE removes its run directory (#1471).
- IsInjective of a record set with a non-set after an empty field, as
  TLC (#1495).

2026-12-28 0.37.3:

Soundness fixes: each could give a wrong verdict, so upgrade.

- Past 2^20 states, a temporal property that read TLCGet (or PrintT) was
  checked partway through the search and could be reported violated
  where TLC finds no error. Such a property is now checked only at the
  end of the search, so on a model that never ends it gives no verdict.
  Wrong since 0.36.2 (#1487).
- With -workers above 1, TLCGet("all") was undefined (#1486).
- -recover forgot the states marked explored at a PickSuccessor prompt,
  so a recovered interactive check counted fewer distinct states (#1477).

2026-12-28 0.37.2:

Soundness fixes: each could give a wrong verdict, so upgrade.

- With -workers above 1, a TLCSet register set by an initial-state
  invariant was not seen by the workers, so Next read the old value and
  states were lost, yet the check said "No error has been found".
  Wrong since 0.24.0 (#1466).
- With -workers above 1, an action's register writes (and _POSSIBLE
  witnesses) could count twice when a successor's invariant set a
  register, so a POSTCONDITION over the registers could fail where TLC
  passes. Wrong since 0.30.0 (#1467).

2026-12-28 0.37.1:

- A set of model values of two types is held unsorted, as TLC (#1415).
- A product, function set or record set with a part that is not a set
  is built as TLC builds it, and fails where TLC fails, with its message:
  UNION of such a product (#1129, #1160), RandomElement of functions
  from a non-set (#1160), and a failing membership or emptiness test of
  a lazy set, with TLC's fingerprint stack trace (#1160).
- A product whose factor can only be enumerated is left unsized until an
  operation enumerates it, as TLC (#1412).
- kSubset makes its elements without walking SUBSET S (#1413).
- TLCSet keeps Nat, Int and other sets it cannot list, so TLCGet gives
  TLC's error rather than an undefined value (#1349).
- Of two configuration errors, the first is reported, as TLC does (#1139).
- A checkpoint writes nothing for an empty array; a sanitized build
  aborted there (#1438).
- tests/tlasm.py, the conformance suite of every tlasm implementation.

2026-12-28 0.37.0:

Features:

- Trace validation: the trace event schema 0.1 (docs/standards/trace.md,
  #181); TraceSpec, a module that trace specifications share (#183);
  OpenTelemetry spans turned into trace events (python/manyan/otel.py,
  #182); and the how-to, docs/trace-validation.md (#173).
- Refinement with history, stuttering and prophecy variables, shown in
  docs/refinement.md (#155); under -strict, a failed refinement shows the
  mapped variables (#155).
- Cancel a running check: manyan_cancel in the C API, which Python's check
  calls on Ctrl-C (#1196). Rust: Options.properties, so a check finds
  modules in a -DTLA-Library path (#1225); a new public field, so a struct
  literal of Options must name it.
- -lncheck final, as TLC: only a finite counterexample stops the search
  (#1290; ManyanOptions.lncheck_end). -simulate stats=basic writes the
  action graph, as TLC (#1280; ManyanOptions.action_stats). -dump dot
  takes colorize, constrained and snapshot, as TLC (#1259).
- -checkpoint and -recover with -continue, as TLC (#1265). -continue
  reports the violations after an invariant fails to evaluate (#1258).
- TLCSet("pause", guard) pauses the check until enter, as TLC (#438).
- A VIEW that leaves out a variable keeps a state's sets that cannot be
  enumerated, such as STRING, as TLC (#1221).

Changes in what a check reports:

- _POSSIBLE predicates are checked before the configuration's
  POSTCONDITIONs (#572). A constant -inv is checked as any invariant
  (#1276).
- Where Next fails and TLC's liveness graph fails on it again, the exit
  status is 255, as TLC (#1005).
- ALIAS prints a successor the VIEW fails on, as TLC (#1378). Errors TLC's
  text places nowhere, and the IR builder's errors, are located (#297).
- -coverage, as TLC: the actions TLC takes again when checking temporal
  properties are counted (#1299); a step's test of a variable it assigns
  is not counted.

Fixes and speed:

- With -recover and several workers, a worker's chunk of the state store
  below the let-go boundary was not checkpointed, so a recovered check could
  lose states and miss a violation (#1441; also in 0.36.20).
- A property over more than 256 values leaked its compiled formulas at
  every state (3,000 states: 478 MB). A state's successors are generated
  once for the liveness checks, and on glibc the memory a state's
  evaluation frees is kept for the next (#169).
- docs/backends.md: -backend stla runs a spec.

2026-12-28 0.36.20:

- With -recover and several workers, a worker's chunk of the state store
  below the let-go boundary was not checkpointed, so a recovered check
  could lose states and miss a violation (#1441; also in 0.37.0).

2026-12-28 0.36.19:

- A record literal keeps its written field order in ToString and in what
  prints it, as TLC: an ASSUME or invariant comparing such a string could
  pass where TLC fails, or fail where TLC passes (#1414).

2026-12-28 0.36.18:

- -validateTrace explains why a trace failed, and -validateReport writes the
  report; CI checks etcd/raft's trace example and records its time and
  memory (#166, #173).
- A property with many strong fairness conditions is split into up to 2^20
  error models, as TLC does, instead of one tableau that ran out of memory
  (#274).
- A declared constant replaced by a definition can be a POSTCONDITION or an
  ALIAS (#1186). -dump is written under -dfid, as TLC (#1369). A temporal
  property's constant parts are printed as often as TLC prints them (#233).
- Each I!x clash of a LET instance under an instance of another arity is
  listed (#513).
- Backends: an index whose release is not a plain word is refused (#638);
  -backend-list -all marks only the installed versions (#325). A refused
  manyan_check_ir has no error location (#639).
- Tests: subset_bound_streamed does a quarter of the work (#730); the
  release sweep masks a field on its own line.

2026-12-28 0.36.17:

- VectorClocks!CausalOrder sorts the log, and fails where TLC does; it
  returned a log TLC rejects, in factorial time (#1365).
- {} \subseteq a product, record set or function set with a non-set part is
  TRUE, as TLC (#1364).
- The next-state action is asked for before the assumptions and temporal
  formulas, as TLC (#1370).
- -coverage, as TLC: actions through an unnamed INSTANCE are headed by its
  statement, fixing 0.36.15's one-word header (#1376); an instanced call's
  substitutes and arguments are counted once (part of #1300); [A]_v and
  UNCHANGED compares of a variable are counted (part of #1077).
- A liveness counterexample under SYMMETRY records the replayed closing
  action (#1371). -dump dot labels an unnamed action UnnamedAction (#1373).
  -tool frames TLC's temporal checking stages (#1279).
- Tests: make test-verdicts, 1551 specifications' exit statuses against
  TLC's. CI: the release run checks the release sweep; gates' fuzz-model
  takes manyan-sem from a hosted job.

2026-12-28 0.36.16:

- TLC is re-pinned to 52a6ba2, and a \div by a negative number stops with
  TLC's error, "The second argument of \div should be a positive number",
  with or without -strict; it gave a floored quotient but under -strict
  (#1367). docs/strict.md drops its row.
- -strict keeps CommunityModules' Java overrides, but for the operators whose
  override answers unlike their definition (#1270).
- -simulate under a VIEW names each step by the action that takes it, where
  TLC crashes (#1253).
- As TLC: an ALIAS prints the successor TLC cannot fingerprint (#1229); a
  string's surrogate pairs are split and rejoined (#835); a recursive
  function's domain error is worded as TLC's once its table is made (#599);
  with -view, an initial state whose view fails throws (#467); a TRUE
  disjunct's action is named TRUE, and no constant definition is split
  (#433); a property that is all the fairness assumed is warned of (#416); a
  violated \EE property is named as the PROPERTY (#355).
- lint-reset sees a function's static as a global (#1268). Docs: -strict
  does not check \AA (#354).

2026-12-28 0.36.15:

- An invariant or property that a configuration's <- replaces by an action
  is refused, as TLC; the model ran (#1200).
- Liveness: a property's fairness pairs are checked on each strongly
  connected component when its normal form is too large to build (#275).
- -simulate: a behavior's liveness conditions are evaluated in TLC's order,
  so a spec using RandomElement walks as TLC's (#1263); with -workers W,
  num= behaviors are generated for each worker, as TLC (#1261).
- -coverage, as TLC: a variable applied as a function is counted (#1294); a
  function defined in a LET no longer fails (#1334); a property through
  INSTANCE is headed (#1340), and an action through INSTANCE is listed as
  I!A (#1342).
- -dumpTrace: the variables keep their order when a module is added
  (#1336); tla action records come in TLC's field order (#1302).
- As TLC: a constant TLCEval keeps its first value (#1106); sets of mixed
  kinds raise comparison errors where TLC raises them (#832); a non-set
  operand after an empty one is not read (#1320); an interval of more than
  100 million elements fails at once (#1321); TLCGet("config") in a
  missing-field error is printed as made (#1347); two junk-input cases
  answer as TLC (#1350).
- Library: manyan_explore no longer crashes without a behavior spec or keeps
  a dead arena after an error (#1296); a check cut short inside a manyan-std
  operator leaks none of its arrays (#1315); manyan_eval's JSON writes a lazy
  function's pairs (#1256).
- Tests: make test-corpus, 4706 module-operator expressions with TLC's
  answers; make test-parser, generated modules read or refused as SANY;
  make test-release-sweep; a metamorphic test of kept values and levels; and
  MapThenSumSet and MapThenFoldSet over 1000 elements, where TLC crashes.

2026-12-27 0.36.14:

- Soundness: no value of TLCEvalDefinition is kept, as TLC; a definition read
  through it, even one that reads TLCGet or comes through an operator
  argument, was taken for a constant, and a violated invariant could pass
  (#1305, #1330). Under -strict it has the level of the state.
- Soundness: IOExec, IOEnvExec and their Template forms run in each state, as
  TLC, which gives them a level of at least 1; they ran once (#1305).

2026-12-27 0.36.13:

- -simulate and -generate under a VIEW or SYMMETRY check a behavior's
  temporal properties on the graph TLC builds of it, and report what TLC
  reports; before, Manyan merged states its own way and could pass a behavior
  TLC finds violating. -strict checks the behavior's own states, merging none
  (#1207; docs/strict.md, row 56).
- A configuration's replacement or value for an instanced name changes only
  the root's references, as TLC (#822); D = [M]v is ignored where D also
  replaces another name (#847); a replaced definition is checked as its
  replacement (#1072); a constant replaced by an operator of another arity is
  refused (#431).
- The search stops at a violating successor before the rest of a wide action
  is built (#962).
- -dfid: a second initial state's error is traced from that state alone
  (#1024); the initial states line is printed for a module with no variables
  (#1027); its messages are framed under -tool (#1025); TLCGet's search counts
  are -1 (#1054); -coverage is counted and printed (#1061); an invariant error
  on an initial state keeps exit 75, documented (#1062).
- -simulate keeps what is bound making an initial state, as the search does
  (#1118).
- SYMMETRY is evaluated where TLC evaluates it, and its errors are worded as
  TLC (#1033, #1034, #1051); a comparison error prints the successor it stops
  at by the ALIAS (#1038); an error met generating a symmetric state's
  successors is reported as TLC (#868).
- -coverage counts as TLC while rebuilding a trace and for the conjuncts of a
  violating step (#1077).
- Errors as TLC: a configuration's lexical errors, keeping the subscript
  warning (#864); error positions for constraints, instanced actions and LET
  conjuncts (#861); five evaluation errors worded as TLC, and the definition a
  Java method leaves a call to evaluated in its frame (#860); a labelled
  non-Boolean constant constraint rejected and its value written on one line
  (#1031, #1032); a record set or product past -maxSetSize exits 75 (#1063);
  a missing INIT reported before the ASSUMEs run (#1056); a nested module's
  locations name the file's module (#1096); a definition whose last parameter
  is an operator refused under RECURSIVE, as SANY (#1087).
- As TLC: a constant drawn inside TLCEval is kept for the name it replaces
  (#845); actions are located as TLC splits them (#846); Any is unequal to a
  typed model value when Any is asked (#821); strings are ordered as TLC
  orders them (#855); kSubset of an infinite set answers for k <= 0 (#970)
  and refuses a second argument that is no set (#1015); [{} -> R] is counted
  without asking R (#1044); no constant POSTCONDITION message follows a
  finite counterexample (#1073); the POSTCONDITION is checked when a temporal
  violation follows an invariant error (#1057); a property named twice is
  evaluated for each (#1052); -tool -generateSpecTE writes the trace spec
  (#1064); the sets a filter or a union is of print sorted (#1251);
  IsInjective takes a set of records, and -strict refuses it (#827); an
  error in an action's \A is met, but with -strict (#1126).
- Parsing as SANY: []ASSUME ... []PROVE is accepted, and it and primed
  recursive arguments are reported (#450); a parametrised instance's
  subscript of WF_ and SF_ parses (#1112).
- -strict: a refusal of TLA+ says what the construct is and what to do
  (#165).
- TXT: Deserialize, and TLC's ClassCastException text for it and Serialize
  (#168).
- tlasm: manyan -test checks a package's models (#304); devDependencies
  (#301); a package's other files come with it, and its jars go to -backend
  tlc (#559); -backend tlc searches the project's tlasm_modules (#1014).
- Tests and docs: TLC's runs get -fp 0 and -seed 0 only where the command has
  none (#1067); make lint-reset passes on macOS (#1076); TLC's handing of
  instance arguments to Java operators (#1099); docs/specular.md's status
  columns (#1049).

2026-12-27 0.36.12:

- Soundness: the assumptions of every extended module are checked, at any
  depth. Before, an ASSUME two or more EXTENDS below the root was skipped, so
  ASSUME FALSE there passed with exit 0, where TLC exits 10 (#1295).
- Soundness: a CommunityModules override no longer takes a function over an
  infinite domain, such as one over Nat, as empty; it errors as TLC does.
  Before, IsInjective, FoldLeft, ToJson and others answered TRUE or a value
  there (#1318).

2026-12-27 0.36.11:

- Soundness: \land and \lor are infix only, not list bullets, as SANY; a
  formula could be read with the wrong grouping (#1235).
- Soundness: a configuration giving rows to what takes no arguments fails, as
  TLC; a model TLC rejects with exit 75 could pass (#1192).
- -strict -simulate checks temporal properties without SYMMETRY, as -strict
  does (#1120); docs/strict.md says the same for action properties with
  fairness.
- A formula's level is bounded through operator arguments, LAMBDAs and
  junctions, as TLC; a valid property was rejected (#1183).
- As TLC: a constant computed twice is warned about once (#1189); no instance
  argument labels the action of an instanced specification (#1154); BagIn
  fails where the element does not compare (#1214); TLCGet("config")'s fields
  come in TLC's order (#1215); -continue names the replayed successor's action
  in its trace (#1233); a liveness counterexample evaluates every state's
  ALIAS before printing (#1230); Json orders a function's keys only where all
  are integers (#1250).
- Python: NUL bytes are refused, and run's output is read as UTF-8 (#1197,
  #1202). Rust: a record, a tuple and a string display as TLC prints them
  (#1198).
- Tests: make test runs test-metamorphic, the liveness checker against
  rewrites of the tests' models, and test-examples, which pins verdicts, state
  counts and time budgets of 19 tlaplus/Examples models (#1144); TLC's ignored
  options and -deadlock with a violation's trace outputs (#451).
- Docs: mbt sample searches no further than a state its test holds in
  (#1223).

2026-12-27 0.36.10:

- Soundness: a temporal property reads TLCGet's counters as the search did; a
  violated property could pass (#1136).
- Soundness: a configuration's [M] line no longer changes the definition the
  configuration names, as TLC; a model TLC rejects could pass (#1194).
- Crashes: restoring levels after a walk within a walk (#1176); a recursive
  fairness with no end under -simulate stops as TLC does (#1117); with -dfid, a
  stack overflow in an invariant is TLC's StackOverflowError, exit 255, and an
  error met while expanding a state again exits with its status (#1121).
- TLC is re-pinned to cc8aa015f, and its hint after an invariant that is not a
  state predicate is printed: "To check a temporal formula, use PROPERTY ..."
  (#580).
- Nested fairness is checked without a tableau for the nesting (#277), and a
  fairness component's nodes are looked up in constant time.
- As TLC: the VIEW is named where a value it leaves out cannot be stored
  (#400); Json writes a function's non-string keys in order (#828); states are
  counted as TLC counts them in three cases (#865); JSON and CSV records are
  printed as records whatever their fields (#1004); actions are labelled and
  located, and a fingerprinted record's fields ordered (#863); an ALIAS is
  shown as TLC shows it in five cases (#862).

2026-12-27 0.36.9:

- Soundness: no value is kept of an expression that reads a variable, whatever
  level SANY gives it; a violated invariant could pass (#1125).
- Soundness: a constant substituted with TLCGet varies, as TLC's level bound
  says; a violated invariant could pass (#1157).
- Soundness: a constant is evaluated before the search at level 1, as TLC; an
  invariant could be taken for a constant TRUE (#1169).
- Soundness: no value is kept for a state of an expression that reads the next
  one (#1174).
- A crash rebuilding a liveness trace: a state's successors are drawn again as
  the search drew them (#1127).

2026-12-27 0.36.8:

- Soundness: a temporal formula's constants are decided as before the search,
  as TLC; a property could pass that TLC finds violated (#1132).
- Soundness: -dfid checks the _POSSIBLE predicates, where it passed one never
  witnessed (#1119).
- Security: -backend-install refuses archive entries that are links leading
  outside the install, or FIFOs (#1037).
- A configuration's c <- [M] op on a declared constant is refused, as TLC
  (#1138, #1137).

2026-12-27 0.36.7:

- Soundness: an invariant or property could pass that TLC finds violated, when
  its level was bound through an INSTANCE or a configuration's replacement
  (#1080, #1084, #1085).
- Soundness: a function reading TLCGet was computed once, where TLC computes it
  where it is applied (#1088).
- With -strict, TLCGet passed as an operator argument is read where it is used
  (#1086).
- tlasm: a manifest that is not JSON is refused, not repaired (#349).
- DyadicRationals: a gcd of 2^31 is reported as TLC reports it (#853).
- The Python wheels ship libmanyan.a, for pyspec's build (#494).
- ReplaceAllSubSeqs' replacement is left unevaluated, as in TLC (#825).
- atoi reads any decimal digit, as TLC (#829).
- An instance's definition through nested instances takes its level from what
  it uses, as SANY (#817).
- When a trace cannot be rebuilt, a step having too many successors, where the
  rebuild was is printed.
- IsFiniteSet(Seq(S)) asks whether S is empty, as TLC (#836).
- An infix operator symbol before IN in a LET's INSTANCE is read, as SANY (#820).

2026-12-27 0.36.6:

- A set past -maxSetSize failed only after its intervals were made; it now
  fails first (#838).
- A configuration keyword with no value now names the keyword's own line (#957).
- Equality of huge intervals is counted as TLC counts it (#854).
- Four selector forms TLC accepts are now accepted (#819).
- A function can be folded over Nat, as in TLC (#826).
- tlasm: the lock is the same whatever the order of the pins (#342).
- RandomElement of an empty set in a step exits 75, as TLC (#837).
- A failing fairness action after a failing step is reported as TLC reports it
  (#852).
- A lost trace state that cannot be printed exits 75, as TLC (#868).
- With -strict, a variable an instance keeps under ENABLED is renamed, as
  Specifying Systems 17.8 says (#899).
- A kSubset is counted and compared without being built, as TLC (#409).
- A formula's level is found walking each LET definition once (#961).
- New tests: configuration comments, keywords, constant syntax and
  replacements; a bare -backend-pin NAME (#977). The oracle suite's failures on
  main are cleared.

2026-12-27 0.36.5:

- With properties, `-continue -workers N` crashed computing the initial states
  in several processes; it now computes them in one (#922).
- A built-in operator given to an instance's constant was not expanded inside an
  action, where TLC expands it (#849).
- An instanced call's operator arguments were checked against only some of its
  parameters; all are now checked, as SANY does (#816).
- A function set over a huge range was counted differently from TLC (#875).
- Operators in a RECURSIVE section now take their level as TLC gives it (#867).
- Printing a set sized its parts differently from TLC (#428).
- An argument already evaluated is read as its value when it is a conjunct, as
  TLC does (#404).
- README: `make test` needs Python 3.12 (#792).
- Manual: the order CausalOrder gives concurrent entries is unspecified (#831).
- tests/pairs compares counterexamples with TLC's, not only exit, error and
  state count (#260).
- New tests: instances in properties, invariants and actions; empty and huge
  sets, interval ends and comprehensions; Bags' local names and SetToBag; type
  errors and property order; fairness in a specification; FoldLeft and
  FoldFunction on wrong arguments, a constant ALIAS and a primed TLCGet.

2026-12-27 0.36.4:

- A constant past 64 bits without -strict printed TLC's crash; it now says the
  number is past TLC's integers and -strict reads it (#296).
- After an incompletely specified successor, a later action's Assert or Print
  ran as the behavior was rebuilt, where TLC stops at the successor's own (#436).
- `-backend` installs failed for URLs with brackets or braces, and for a relative
  MANYAN_HOME with a colon (#328).
- Under -continue, a constraint's error TLC cannot fingerprint was printed
  twice (#464).
- An ALIAS or POSTCONDITION naming a constant was "not defined", where TLC says
  it cannot be a constant (#632).
- With `-continue`, an `Assert` that fails in the `VIEW` lacked the
  `EvalException` line TLC prints between its two reports (#770).
- pyspec: a spec nested too deeply, or not UTF-8, ended in a Python traceback
  (#629).
- pyspec: a second model() of a name in models.py silently replaced the first
  (#640).
- Under a `VIEW` that hides states, liveness is searched on TLC's graph, and
  fails only on a successor's predicate the property uses (#356, #798); a
  liveness error there is reported as TLC reports it (#841).
- Liveness under `SYMMETRY` is checked on TLC's graph (#839).
- A merged `[]<>` stays at action level, so the counterexample cycle takes
  a step, as TLC's does (#468).
- `SUBSET` of a product too large to count ran out of memory; it fails as
  TLC, counting the product first.
- `RandomElement` of an empty interval fails as TLC does.
- A value the configuration gives a definition is a constant, as TLC; given
  both `K = v` and `K <- D`, the replacement wins (#823, #848).
- With an initial predicate that has no states, `NEXT` is no longer asked
  for, as TLC (#834).
- `[{} -> R]` is one function even where `R` is too wide to count (#833).
- An instanced constant `I!D` whose evaluation sets a register with
  `TLCSet` was kept as a constant, so later uses missed the register; it is
  evaluated at each use, as TLC (#842).
- A `StackOverflowError` is reported as TLC reports it (#226, #857).
- The manual lists TLC's crash on a trace state it cannot recover, which
  Manyan does not copy (#856).
- A FALSE or non-Boolean conjunct of a `SPECIFICATION`, reached through a
  `LET` or an operator argument, was taken as part of Init; it is followed as
  TLC follows it (#815).
- Unbounded recursion through a temporal formula passed; it ends as in TLC,
  with an error (#850).
- `TLCGet("level")` in a `VIEW` under liveness was the permuted state's
  level, so a violation TLC reports was missed; it is 1, as TLC (#840).
- A `WF` subscript with a component that cannot be compared stopped with a
  comparison error where TLC finds the violation: the subscript is compared
  up to its first difference, as TLC (#858).
- `LET` values and lazy arguments that print were kept where TLC evaluates
  them again, and once the other way round; they are evaluated as often as
  TLC evaluates them (#843).
- An action operator's unused argument was evaluated once at startup to
  label the action; a `TLCSet` there fails as the actions are split, as TLC
  (#844).
- `f[x]` and `EXCEPT` paths were evaluated in another order than TLC's, so
  errors differed or were lost (#851).
- An operator or `LAMBDA` with a constant body given to `FoldFunction`,
  `Quantify` and like overrides is refused, as TLC refuses it (#824).
- manyan-sem: given both `C = v` and `C <- D` in a configuration, `<-` wins
  in either order, as TLC (#803).

2026-12-26 0.36.2:

- `make lint` and `make test-again` fail on a global that is neither reset between checks nor listed as kept (#502).
- A failing spec test now shows how its output differs, without `--verbose` (#300).
- With `-dfid -continue`, an action property that fails to evaluate exits 255, as TLC does, not 13 (#779).
- Liveness under a `VIEW` that hides no state is searched as TLC searches
  it, and prints TLC's counterexample, such as with a `CONSTRAINT` (#356).
- After an error with no call stack, such as a non-Boolean constraint or a set past `-maxSetSize`, say so as TLC does (#771).
- With `-dfid`, after an error computing a state's successors, print the nested expression positions as TLC does (#772).
- `make manyan` failed with Apple clang 11 (macOS 10.15) (#790).
- With `-view`, the initial state an error was met with prints as the view's
  value, as TLC (#796).
- `-metadir` failed on a macOS volume under 256 GiB with `cannot map
  .../store` (#791).
- A [][Next]_v whose subscript holds a literal now warns, as TLC does, that it
  could not determine whether it contains all state variables (#417).
- An error under UNCHANGED of an instance's operator listed the call's and the
  INSTANCE's positions more often than TLC does (#437).
- An initial state holding a value TLC cannot keep, as Seq({"a"}), was reported
  without the positions TLC lists (#242).
- An error inside TLCEval did not name its Java method, as TLC does (#234).
- Constant definitions are evaluated before the configuration's invariants,
  INIT and the rest are looked up, as TLC does, so their Print shows before
  such an error (#233).
- An invariant that reads a variable only through an operator argument is warned of as constant-level, as TLC does; not with `-strict` (#216).
- A configured name that is constant through an INSTANCE replacing a variable by
  a constant was not treated as one: no constant-level warning for a TRUE
  invariant, as TLC gives (#418).
- `-add` and `-remove` replaced a symlinked tlasm.json with a regular file, and
  widened its permissions (#347).
- `manyan-sem` read the first of a constant given twice in a configuration,
  where TLC and Manyan take the last (#747).
- A TLCSet counter in an action ended lower than TLC's under WF, SF or a
  <>[] of ENABLED, which TLC evaluates twice in a state (#440).
- TLCGet("config") lacked the install and the fingerprint, which TLC has (#439).
- An INSTANCE was accepted where the module defines with arguments a name the
  instanced module declares as a constant or variable (#202).
- -backend-install crashed when another process removed the install between
  its two looks (#667).
- A NUL byte in a string of the configuration was read as the byte 0x01, so
  two different strings were equal (#626).
- A stack overflow in Init or on an initial state left out TLC's block saying
  its error call stack is empty (#603).
- Where an action property fails to evaluate and the next-state action then fails as the step is rerun, the run ends with TLC's positions, counts and exit status (#435).
- After an action property failed to evaluate, Next's Print did not run again
  as TLC reruns the step (#602).
- A state holding a union with a set too big to enumerate ended in an unexpected
  exception as it was printed, not in TLC's fingerprint error (#432).
- A constant invariant that fails ran its Print once more than TLC (#601).
- An error in one [] property was reported where TLC reports another's
  violation, found first (#544).
- pyspec: an instanced module's Constant(v) default replaced the root's
  constant of the same name (#622).
- pyspec: the @invariant, @temporal and fairness of an instanced module went
  into the root's model, so a valid spec was refused (#623).
- FALSE passed to an operator of an INSTANCE in a property was not seen: the
  spec is trivially false, as TLC says (#465).
- A PROPERTY defined as a literal that is no Boolean is evaluated on the
  initial state, as TLC does, not refused with the configuration (#430).
- A failing Assert exited 255, not 14, in an invariant with -continue, and 14,
  not 255, where a temporal property's value cannot be fingerprinted (#627).
- -backend with a checker.json that takes {config} by position, and no cfg,
  ran the checker without the module and exited 0 (#637).
- A SPECIFICATION with a LAMBDA or LET operator naming a parameter of the
  operator around it had no initial state predicate (#571).
- An invariant replaced by a Boolean constant was "not a state predicate" where
  the definition it replaced was temporal (#631).
- A constant replaced by an operator and named in the configuration, as an
  invariant, was "not defined" (#625).
- P <- TRUE, FALSE or BOOLEAN for a P with parameters was refused as an
  undefined identifier (#624).
- A configuration with C <- TRUE and D <- C, which TLC refuses, was checked
  (#630).
- SIGTERM or SIGHUP ended Manyan but left the -backend checker running (#582).
- tlasm installed new modules and wrote no lock when tlasm_modules held a
  directory named as a module it could not remove (#636).
- A -backend-remove stopped part-way left an install that counted as installed
  and could not run (#669).
- Two tlasm commands at once could fail with "cannot write" (#635).
- tlasm rewrote a number of tlasm.json it could not hold, as 9007199254740993,
  or 1e400 as inf (#633, #634).
- -lint refused `[]` or `<>` over a LET with an action, where SANY accepts it
  (#442).
- -lint refused the name of a DEFINE step in a DEF list, where SANY accepts it
  (#443).
- -lint accepted `!:` after an operand selector, or not after a name, where SANY
  refuses it (#444).
- -lint accepted a selector of an update of EXCEPT, as `E!2`, where SANY refuses it
  (#445).
- -lint accepted a label on a nested ASSUME ... PROVE where a label is not allowed,
  where SANY refuses it (#446).
- -lint accepted an INSTANCE step of a module nested in the file, where SANY reads
  it as a file too and reports it twice defined (#448).
- -lint accepted proofs nested more than 100 deep, where SANY stops with a parse
  error (#447).
- A tab between the dashes of a module header and MODULE was read as a header,
  where SANY gives a parse error (#449).
- -lint gave other errors than SANY for built-in operator symbols declared, an
  instance of a parameterized module in a path, an INSTANCE that meets an
  operator for a constant, a LET that hides a parameter, a step named `<*>a`,
  an undefined operator symbol as an argument, a step HAVE, TAKE or WITNESS
  with a proof, `WF_[v]`, `{a ∈ b : c ∈ d}` and `-|-` (part of #450).
- A temporal violation on a state space without end was never found, and
  the check ran out of memory; the properties are now checked during the
  search too, from 2^20 states expanded, then at each four times as many (#554).
- CHOOSE over SUBSET of a set of more than 24 elements failed (#408).
- A product with a factor such as [SUBSET (1..33) -> {"z"}], of one element
  over a huge domain, was an overflow error (#410).
- A SYMMETRY of two sets' permutations together, as Permutations(S) \cup
  Permutations(T) of 6 and 4 model values, ran out of memory (#411).
- RandomSubset of an empty function set, record set or product with a part
  such as Int was an error (#412).
- `ToString` and `Assert` showed the pairs of a function made by `@@`, and the
  fields of a record in `Assert`, in the order of the names, where TLC shows
  them as written (#558).
- Under a VIEW, a property was reported violated by a fair step to a state
  of the same view that breaks a `[]` under `<>`, as a `~>` negated has;
  TLC takes no such step (#619).
- A FALSE conjunct of the SPECIFICATION that reads a variable an instance
  replaces by a constant was taken into the initial predicate, and no state
  was checked; it is TLC's "trivially false" error (#553).
- A set with `Any` in it was empty or not as Manyan chose, where TLC refuses
  "Shouldn't call isEmpty() on value ANY"; `-strict` keeps the answer where
  an empty factor decides (#555).
- `Cardinality` and `ToString` of a record set, product or set of functions
  with a field TLC cannot count gave a value where TLC refuses; `-strict`
  keeps `0` for `Cardinality` of an empty one (#556).
- An initial or next state from a set too large to hold, as SUBSET (1..60)
  or 0..800000000, exited 75 or ran out of memory (#406, #407).
- `TLCEval` of a constant set of values that do not compare, as `{1, "a"}`,
  gave the set where TLC refuses; `-strict` keeps it (#557).
- `-workers AUTO` was refused unless written in capitals; it is read in any
  case, as TLC (#424).
- `-config NAME` without `.cfg` was not found; it is read as `NAME.cfg`, in
  the working directory or beside the module, as TLC (#420).
- A missing configuration file is reported with TLC's message (#243).
- A configuration cut off at its end, and an empty argument list in one, are
  reported as TLC reports them (#421, #422, #441).
- An error raised while reading the configuration has TLC's
  unexpected-exception header (#427).
- `-backend` reports the signal that killed the checker, and exits 255
  (#327).
- SIGTERM and SIGHUP are passed on to the `-backend` checker, and SIGTERM or
  SIGINT removes the scratch directories of tlasm, `-backend` and `-join`
  (#343, #582).
- A `POSTCONDITION` or `ALIAS` that is a numeral or a string is taken as TLC
  takes it (#358).
- `-difftrace` diffs a state whose `ALIAS` is not a record against the state
  before it, as TLC (#415).
- An `ALIAS` record chosen by `IF` or `CASE` is printed in the order of the
  record it chose, as TLC (#414).
- `-vacuity` counted the steps and parts that `ENABLED` tries (#344), told
  of an action with arguments once rather than of each call and binding
  (#353), and looked for an implication's antecedent outside `[]` and `<>`
  beyond the initial states (#352).
- The states left on the queue after an error in a `CONSTRAINT` are
  reported, as TLC (#413).
- The nested positions of an error in a temporal `PROPERTY` were lost past
  a probe of an `IF` or a quantifier (#360).
- An error in the `VIEW` is reported as TLC does: its evaluator's message,
  with the state's call stack and no fingerprint stack (#357, #425, #463).
- With `-nowarning`, the conjuncts left after every variable is assigned are
  generated as actions, as TLC (#403).
- A bare variable as a specification is refused, and a state that `Init`
  leaves incomplete is reported, as TLC (#419, #423).
- The IR refuses to check a builder whose nested module is not ended (#346),
  and gives `-.` of a numeral as a negative constant, as `int` does (#295).
- A comparison error of a difference with an unsorted set is worded, and an
  interval's elements printed, as TLC (#426).
- An unassigned subscript of `<<A>>_v`, each tuple nested in it (#359), and
  a call replaced through an unnamed `INSTANCE` (#258) were listed more than
  once in an error's nested positions.
- `S \cup T` of sets TLC keeps as written is enumerated with S's elements,
  then T's, as TLC (#402).
- The errors of `SelectSeq`, `SortSeq`, `\div`, `SUBSET`, `<>`,
  `RandomElement`, function sets and `SYMMETRY` are printed as TLC prints
  them (#429).
- `-lint` gives SANY's outcome on 11 of the 14 modules of #450.
- Constant definitions are evaluated before the configured names are
  looked up, as TLC.
- examples/pyspec builds a spec into one static executable (#493), and has
  ports of all 157 tlaplus/Examples models it covers.
- `manyan-sem prove` reads operator symbols in `DEF`, a module of theorems
  without the `LOCAL INSTANCE`s it does not export, and one that reaches a
  module twice; it leaves a step open where it times out, where an `INV1`
  invariant fails, or where a theorem's proof fails, so the file builds
  (#177, #263, #265, #267).
- The manual lists the TLC bugs Manyan does not copy (#859).

2026-12-26 0.36.1:

- The JSON parser of tlasm, -backend and -mcp read past a text that ends in a
  backslash inside a string (#628).
- A -join worker read past a coordinator's message cut short of the lengths it
  gave (#666).
- SYMMETRY naming a declared constant whose value is {} crashed (#618).
- A -join worker removed any file a coordinator named after a NUL byte in a
  file name, without -allow-io (#621).
- Printing an empty product or record set with an infinite part, as Int \X {},
  or functions over an infinite domain, succeeded where TLC fails (#428).
- -strict refused a property no behavior can violate as TLC's tautology,
  where TLA+ has it hold (#375).
- An invariant with TLCSet was warned of as constant, a POSTCONDITION with
  SubBag refused and a property with SubBag called a tautology, where TLC
  takes none of them for a constant (#310).
- Seq(S) as a key of a function stopped with an error where TLC finds it
  (#518).
- SUBSET Int as a key of a function, as in `SUBSET Int \in DOMAIN f`, stopped
  with an error where TLC compares the two SUBSETs by their sets (#512).
- A SYMMETRY set holding a tuple crashed, or a set of tuples passed, where TLC
  refuses it (#524).
- A property with a finite counterexample was reported violated where TLC
  stops at an error in a state it finds first (#248).
- A property as `~(IF FALSE THEN []FALSE ELSE FALSE)` was checked, where TLC
  refuses it as a formula with an action (#222).
- Print and PrintT showed a function with SUBSET Int as a key, where TLC fails
  to print it (#519).
- manyan_ir_locate_part on a module node could write past its buffer; it is
  now an error (#521).
- A second check in one process after one with -result used the closed file
  (#522).
- Under SYMMETRY, a state whose permutations hold values of different
  kinds completed, where TLC stops as it compares them (#396).
- A LET's INSTANCE redefining a name could crash (under RECURSIVE, or built
  as IR), warned of each definition instantiated, where SANY warns of the
  name alone, and was accepted as defining a name declared RECURSIVE (#503).
- `-strict` reported a violation no fair behavior has, or missed one, for a
  temporal property under SYMMETRY; it now checks such a model without the
  symmetry (#523).
- `LET IN e`, with no definition, was accepted; it is a parse error, as
  SANY's (#520).
- A LET's f[x \in S] applied, then used whole (DOMAIN f), evaluated every
  element again; it is one value, lazy where applied first, as TLC (#397).
- A SPECIFICATION built through an operator argument had no initial state
  predicate (#382).
- A CONSTANT of the configuration may name an instance's definition, I!D = v
  or I!D <- E, as TLC (#393).
- TLCSet of a value holding a set of mixed kinds was an error (#399).
- CommunityModules' PointOnLine, DyadicRationals' Reduce and Half, and
  UndirectedGraphs' SimplePath and AreConnectedIn give what TLC's Java
  gives (#401).
- A POSTCONDITION using _Possible's _Counts, or TLCGet("all:named"), saw no
  counts of the _POSSIBLE predicates (#405).
- A product or record set with an empty factor, beside values TLC cannot
  compare, raised a comparison error on =, Cardinality or \A (#398).
- An argument or LET name used unprimed, primed, then unprimed again was
  evaluated a third time, so two unprimed uses could differ (#386).
- With C <- D, a D that draws at random or prints was computed once, where
  TLC computes it at each use of C (#385).
- A definition of no parameters that sets a register with TLCSet ran once,
  where TLC runs it at each use (#384).
- An integer overflow, or what else a later disjunct does, was missed after
  `TRUE \/` in a definition of no parameters used in an action, where its
  variables stand only under an operator such as `*` (#395).
- `UNCHANGED` of an instanced module's definition was "undefined"; it
  keeps the substituted variable (#379).
- `ENABLED` through an instance keeps a primed argument's first value, as
  TLC; `-strict` reads each successor's (#380).
- The configuration's replacement of the `SPECIFICATION` is the
  specification, as TLC (#381).
- A lone carriage return ends a `\*` comment, in modules and
  configurations (#383).
- A definition replaced by a constant is its configured value inside an
  instance too (#387), and the configuration's `D = v` leaves `I!D`,
  through a named instance, as the module has it (#388), as TLC.
- A model value is in no `Seq(S)`, function, record or product set:
  `FALSE`, as TLC, not an error (#394).
- Under a VIEW, a property was violated by a fair step back to a state that
  follows another such step, where TLC sees only the first; `-strict` still
  reports it (#497).

2026-12-25 0.36.0:

- After an invariant violation, the temporal violation TLC also reports, a
  finite counterexample of its checks, was missing (#466).
- `manyan -backend NAME[@VERSION] SPEC` runs another model checker (TLC,
  Apalache, tlc-rs and others, built by soasme/tlaplus-mc-standalone) with
  Manyan's options in its own spelling, and reports Manyan's exit status
  (docs/backends.md). `-backend-list`, `-backend-install`, `-backend-remove`
  and `-backend-pin` manage them. A download is kept only if its SHA-256
  matches the release's index, and the pin's in `tlasm.json` where it has
  one for this system (#172).
- With a VIEW, a liveness violation no behavior has was reported: a step
  the view hides counted as fair, though the state it leads to breaks the
  property's negation (#462). Known issue: when two successors share a
  view and the first is the state itself, a violation TLC does not report
  is still reported, its trace without the fair step (#497).
- A RECURSIVE temporal operator that never ends on a state-level guard
  crashed; it is TLC's StackOverflowError (#377).
- A quantified instance property failed with "identifier is either
  undefined" where the instance's initial predicate reads the quantifier's
  variable; it reads it, as TLC (#378).
- A constant `ASSUME ... PROVE` theorem named as a `PROPERTY` crashed
  through the IR; it is TLC's error (#452).
- The configuration: string escapes and a NUL between tokens are refused,
  and a NUL in a comment is read past, as TLC (#389); `NEXT`, `INIT` or
  `VIEW` replaced by a constant is refused (#390); `C <- TRUE`, `FALSE` or
  `BOOLEAN` is that value, not an undefined identifier (#391); a constant
  named as a property, invariant or constraint is checked as its value
  (#392).
- tlasm took a `tlasm.json` it could not read for none, and `-backend-pin`
  wrote a new one over it, losing its name and dependencies; `-add`,
  `-remove`, `-lock` and `-sync` read it the same way. It is now an error,
  and nothing is written (#322).
- examples/pyspec ports more of tlaplus/Examples: FourQueens, MCFindHighest,
  MCAlternatingBit, the allocator refinement, MCParReach, MCEcho and others
  (#374, #454, #455, #459).
- The oracle is TLC a121004, the v1.8.0 jar rebuilt again on 2026-12-24
  (its checksum stopped matching, so every CI job that fetches it failed).
  `BagIn(e, B)` is `e \in DOMAIN B` whatever `B`'s counts, as `Bags`
  defines it and TLC now computes it: `BagIn(2, 2 :> -1)` is `TRUE`, which
  only `-strict` gave before. `BagIn` of a value no function is TLC's new
  error, not its NullPointerException. `TLCGet("revision")` is a121004's.
- The oracle's jar is assembled (tests/tla_jar.py) from parts at fixed
  URLs, each pinned by checksum: Central's snapshot of a121004 and the
  libraries its release bundles, from that commit's `lib/`. The release's
  jar, rebuilt in place at each upstream commit, broke every CI job that
  fetched it, three times on 2026-12-24.

2026-12-25 0.35.2:

- A `-join` worker wrote, and removed after the check, any file the
  coordinator named, by a path outside its directory too, even without
  `-allow-io`. A name that is a path is now refused; a coordinator only
  ever sends a module's name (#339).
- A `SPECIFICATION` conjunct other than fairness that TLC refuses (an
  action not of the forms `<>[]A` or `[]<>A`) passed with exit 0; as
  TLC, it is now that error (255), and a conjunct that is FALSE makes the
  properties a tautology (77). With `-strict`, the first is checked, as
  manyan-sem does (#337).
- `-recover` read a checkpoint with a flipped bit as it was: a crash, or
  other counts. A checkpoint now ends with sums of its bytes, which
  `-recover` checks first: a damaged one is refused ("it is damaged",
  255) (#351).
- `-workers 2` or more could be dozens of times slower on a level of many
  states after one of few states with many successors: each part of the
  level cleared a claim table sized for the whole level. Each part is now
  sized by the successors of the part before (#350).
- tlasm took a `tlasm.json` or `tlasm.lock` it could not read (no
  permission) for none, and `-sync` then removed every module and wrote an
  empty manifest. It is now an error, and nothing changes (#336).
- A module file `-remove` or `-sync` could not delete was reported as
  removed, with exit 0; it is now an error naming it (#341). A `-sync`
  whose write failed part-way left some new modules beside the old lock;
  all new files are now written before any replaces an old (#340).
- Rewriting `tlasm.json` garbled what tlasm does not read: a surrogate
  pair (`\ud83d\ude00`) became two invalid characters, a string with
  `\u0000` was cut there, and an integer past 2^53 lost its digits. They
  are now kept (#348).
- The C IR: a module named twice freed its name twice, aborting the host
  (#338); a check the builder refused left `ManyanOptions.result`
  unwritten, where it is now the result of no check (#345).
- examples/pyspec, a frontend in Python syntax on the IR, with ports of
  tlaplus/Examples' models, each checked against its original's state
  graph (`make test-pyspec`) (#306).
- Known issue, fixed in 0.36.0: `PROPERTY T`, where `T` is a theorem whose
  statement is a constant `ASSUME ... PROVE`, crashes Manyan; TLC refuses
  it as a theorem it cannot check (#452).

2026-12-24 0.35.1:

- The Python and JavaScript IR's `int` truncated an integer past 64 bits
  (`ir.int(2**70)` was 0). Such an integer is now its numeral, of any
  size: TLC's error by default, `-strict`'s integer (#294).
- `-memory` was refused ("cannot be kept on this system") on Linux where
  RssAnon reads 0 kB, as recent kernels' per-CPU counters can for a small
  process on many cores. A zero is a reading; where RssAnon reads 0 the
  memory is smaps_rollup's (Pss_Anon, else Anonymous), during the check
  too, and only memory no source gives is refused (#292).
- The oracle is TLC 8650790, the v1.8.0 jar rebuilt on 2026-12-24
  (tlaplus#1559): a temporal property's counterexample whose cycle comes
  back into the state it starts in goes back to that state, as `-strict`
  printed it, where it was printed stuttering there. `TLCGet("revision")`
  is 8650790's.
- A failing `Assert` in an action property, an invariant on a state
  outside the `CONSTRAINT`, a `CONSTRAINT`, an `ACTION_CONSTRAINT` or a
  temporal property TLC evaluates on each state exited 255, where TLC exits
  14; in a temporal property's tableau on an initial state it exited 14,
  where TLC exits 255 (#225).
  One TLC cannot fingerprint (in a function it computes to compare)
  still exits 75, as TLC; so does an invariant TLC's replay cannot
  fingerprint outside the `CONSTRAINT`, which exited 255, with the
  invariant's fingerprint stack (#227).
- An invariant failing to evaluate on a state outside the `CONSTRAINT`, or
  a step of it failing as TLC replays it, printed no nested positions,
  where TLC prints the invariant's, or the step's, as with `-continue` and,
  outside the model, `-dfid` (#227). Eight tests' expected outputs, blessed
  without them, are TLC's now.
- The API's result (`ManyanResult`, `-result`) held a garbled value for a
  state variable that is a filter (`{f \in [1..2 -> {}] : P}`): the filter
  could not be copied, and its arena was freed. It is now kept as its
  elements, as TLC holds it.
- `WF_<<x, y>>(A)`, `SF_<<x, y>>(A)` or `ENABLED <<A>>_<<x, y>>` where `A`
  leaves `y'` unassigned passed or reported a violation; as TLC, which makes
  the tuple `<<x, y>>'` whole, it is now an error at `y'`. With `-strict`
  `y'` is free, as before (#253).
- A POSTCONDITION TLC cannot resolve (not defined, constant, with
  arguments) went unreported after a violation by an initial state, which
  TLC reports with the state, then the violation again (exit 151), and
  after a temporal violation, where TLC throws it (exit 1) (#203).
- A constant definition that calls a CommunityModules operator TLC computes
  in Java (FoldSet) was no constant where the operator's TLA⁺ body binds a
  variable's name: a FALSE CONSTRAINT passed, and a TRUE INVARIANT went
  unwarned. A POSTCONDITION Manyan computed once but TLC does not (Max,
  Range, binding such a name) was refused as a constant, where TLC checks it
  (#211).
- An error a standard module's operator raises in an ACTION_CONSTRAINT
  (`\div` or `%` by 0, `Head(<<>>)`) was wrapped as an unexpected exception,
  where TLC reports it plainly (#212).
- After an error in an ACTION_CONSTRAINT the closing statistics said 0
  states left on queue, where TLC counts its queue (#214).
- An error in a CONSTRAINT on an initial state, or in the VIEW of a
  successor, left out the nested expressions TLC prints after it (#213);
  with -continue Manyan went on to check the properties, where TLC stops
  (#219).
- A temporal violation TLC reports after a successor that leaves a variable
  out, the finite counterexample its temporal checks stop at once the state
  is added, was missing (#215).
- A constant VIEW was refused before the properties, constraints and action
  constraints, where TLC refuses it after them: a trivially false property
  or a FALSE constraint is TLC's error (#204).
- WF_v(A) or SF_v(A) where A leaves a variable of v without a next value
  failed as an undefined identifier, where TLC gives its own error, at v
  (#205).
- With -view, a VIEW and an ALIAS, a trace printed each state as the view,
  where TLC prints the alias (#217).
- An error a standard module's operator raised in a set filter's predicate,
  as TLC tests membership in the set, was reported as itself, where TLC
  cannot decide if the element is in the set (#220).
- After an UNCHANGED conjunct, the nested expressions of a later error left
  out UNCHANGED's argument and its tuple's elements, which TLC lists (#218).
- An error in the operator a Java method applies (FoldLeft, FoldSet,
  FoldFunction's LAMBDA) left out of the nested expressions the values made
  in it, which TLC lists (#221).
- Constant definitions that call each other, as `D <- [N] E` where `E`
  calls `I!D`, overflowed Manyan's own stack (a crash, exit 139) where TLC
  reports its StackOverflowError (since 0.31.0 at least).
- A filter of `[D -> {}]` over an infinite `D` (`{f \in [Nat -> {}] : P}`)
  failed to enumerate `D`, where TLC gives `{}`: the filter now asks, as
  enumerating the set does, whether it is empty first (#254).
- In a temporal formula, `\E` or `\A` over a set with no elements whose
  body reads the state was kept as a state predicate, so
  `(\E q \in {} : P) ~> Q` evaluated `Q` and stopped on its error; as TLC,
  which expands the quantifier into its cases, it is now `FALSE` or `TRUE`
  (#255).
- `mutants-sem` was not rerun: `lean/` is unchanged since v0.35.0 but for
  its version string, and v0.35.0 passed 141/141.

2026-12-23 0.35.0:

- With a Homebrew Clang, the profile-guided build took Apple's
  `llvm-profdata`, which refuses the newer Clang's profiles. It asks the
  selected Clang for its own (#179, by Zhiting Zhu).
- A configuration's `D <- E` made `I!D` a call of `E` too, where only
  `D <- [M] E` does in TLC: a replacement that calls the definition it
  replaces through an instance (`LET B == INSTANCE M IN B!D`) recursed until
  a StackOverflowError, as in tlaplus/Examples'
  MCCheckpointCoordinationFailure (since 0.33.0). A definition an unnamed
  INSTANCE brings is the root module's, which `D <- E` replaces (#224).
- With a view or symmetry and a property, an action constraint that fails
  to evaluate left the step it failed on out of the error trace, as liveness
  checked up to the error evaluated it again (#240).
- The IR: `manyan.h`'s `manyan_ir_*` builds a model in memory, as the parser
  builds it from text, and checks it in process, for frontends such as a
  Quint translator (docs/frontend.md); Rust, Python and JavaScript have it too.
- With -strict, temporal formulas past TLC's fragment are checked:
  `<><<A>>_v` and `[][A]_v` nested anywhere (#151), and `F -+-> G` of safety
  formulas (#152). Without -strict, TLC's errors stay.
- With -strict, `\EE` and `\AA` of a safety formula over a small finite
  domain of the hidden variable are checked (#154, Hidden variables in
  docs/manual.md). manyan-sem does not decide `\EE` yet (#150).
- `-strict -lint` warns where a specification may not be machine closed:
  a fairness condition that adds safety (#153).
- `-vacuity` warns, after a check that finds no error, of what may have
  passed for want of anything to check: an action never enabled, an
  implication whose antecedent never holds, `P ~> Q` with `P` unreachable, a
  `WF` or `SF` whose action is never enabled (#161).
- `-minimize` prints a shortest counterexample to a temporal property,
  with, for each `WF` and `SF` conjunct, whether its action is taken in the
  loop or why it need not be (#162).
- The oracle: CommunityModules 202612160103, with TLC 1.8.0, now a release.
  IOUtils' TXT Serialize and Deserialize differ from TLC where docs/std.md
  says (#168).
- Under a VIEW or symmetry, a temporal property's check kept what it made
  generating each state's successors again, for every state: etcd/raft's
  trace validation took 1 GB at 2,000 events and was killed on its whole
  log. It is dropped after each state, as the search drops it: the whole
  log (4,888 events) checks in 1.3 GB, 2,000 events in 165 MB (#167).
- `manyan -add`, `-remove`, `-lock` and `-sync` get TLA+ modules from git repositories
  (tlasm, docs/tlasm.md), and a check finds them in the project's `tlasm_modules/`.
- With -strict, a module the user supplies with a standard module's name
  (their own FiniteSets.tla) means what it defines: its Cardinality, not
  TLC's Java one, which Manyan still gives without -strict, as TLC.

- At an error evaluating the spec, TLC's nested expressions, the
  positions it was evaluating, are printed as TLC prints them (message
  2103), where Manyan printed only the blank line that ends them: for an
  error in the initial predicate, a step, an invariant or the like.
  Liveness, action properties, constraints and some others still leave
  them out; tests/spec_runner.py's NESTED_KNOWN lists those tests.
- A conjunct of a specification or property that TLC has the value of
  before splitting it (a constant definition such as `Never == 1 < 1`, a
  declared constant, a definition through an instance without parameters)
  is that value: the spec is trivially false, or cannot be used, exit 151,
  where Manyan reported a violation or passed
  (tlaplus/model-checker-hardening manyan-038).
- A lazy function compared with itself, or inside a value compared with
  itself, is computed, and its error reported, as TLC does; `-strict`
  still finds a value equal to itself (manyan-039).
- manyan-sem: where two modules a module extends define one name
  differently (SANY only warns, each keeping its own), ref gave the later
  one's uses of its own definition the first's, and could say an invariant
  holds that TLC and Manyan find violated. It now answers unknown there;
  where the later one does not use it, it keeps the first as before. A
  definition that another extended module has as a CONSTANT or VARIABLE,
  which SANY rejects, is undefined (`tests/ref/Clash*`).
- When the next-state action fails on a state and a temporal property or
  fairness condition fails on it too, the exit status and report are
  TLC's: an error TLC catches there ends the run without the next state's
  call stack (exit 255), and one of a value it cannot fingerprint leaves
  it (75); `WF` and actions are evaluated on the stuttering step and the
  successors already found, and with `-continue` the next-state error is
  reported again after the property's (hardening #673).
- manyan-sem: a property `F -+-> G` of safety formulas F and G gets a
  verdict, proved against the meaning of `-+->` (#150).
- manyan-sem: a module that SANY refuses is refused: a USE or HIDE outside a
  proof that names nothing the module has, LOCAL USE or LOCAL HIDE, a
  declaration or theorem between RECURSIVE and its definition, or a bound set
  that names a variable it binds.
- manyan-sem prove: `tla` closes more steps: integer `\div`, `%`, `<`, `>` and
  `IF` (by omega, within a budget), facts of sets and sequences, and `Nat`,
  `Int`, `BOOLEAN` and `STRING` written out.
- manyan-sem prove: more modules are read: one that extends a module with
  INSTANCEs (its ASSUMEs become hypotheses), one reached twice by EXTENDS,
  PICK of several variables, WITNESS, and NEW VARIABLE in ASSUME.
- manyan-sem prove: INV1 of two steps, where the invariant proved is the
  property.
- manyan-sem prove: `<Thm>_spec` is stated over a constant set, a range
  `a..b`, or a set the module defines.
- manyan-sem prove: an error goes to stderr with exit 1.

2026-12-23 0.34.0:

- manyan-sem prove (experimental): `manyan-sem prove M.tla` writes a Lean
  file with a goal for each step of `M`'s `THEOREM`s, each proved where it
  can be and left `sorry` where it cannot: INV1, WF1 and SF1 (fairness
  under `\A` too), refinement, `ASSUME`/`PROVE`, `SUFFICES`, `CASE`,
  `PICK`, `TAKE`, `HAVE`, `DEFINE`, and `grind` on the rest. A theorem
  none of whose steps is left open is proved of the module as written; a
  temporal one, of the formula the checker's verdicts read. What it reads
  and writes may change in any release (`lean/README.md`).
- manyan-sem prove: a generated file refuses a name it does not define
  (`autoImplicit false`); Lean would take an undefined name as one more
  hypothesis, and so assume what it should prove. No file this release
  writes did; `tests/prove/check.sh` fails where a theorem's claim has
  no `_steps` or `_holds`.
- manyan-sem: a module that extends a file named as a standard module,
  as SANY's VoteProof does, was refused with "undefined"; its operators
  are now in scope (`tests/ref/localstd`).
- manyan-sem: a parameter of a recursive operator primed (`a'`,
  `UNCHANGED a`, a subscript, or passed to an operator that primes it)
  is refused, as SANY refuses it (Specular CR-D-23, `tests/ref/recprimed`).
- manyan-sem proof: a definition the configuration replaces, `D <- E` or
  `D = e`, is proved as written: the module without it, `D` a constant
  (`asWritten`). 13 lines of tests/spec gain "as written"
  (`checking/invariant_leaves`, `config/definition_value`, `tlc/test23`).
- Manyanlib.Types: the rules type `SelectSeq` (T94) and `EXCEPT` of any
  path and any number of updates.
- Parsing as SANY (#144): in its own definition, a function of a tuple
  applied to two arguments, `f[x - 1, y]`, is accepted; a temporal
  argument to a `RECURSIVE` operator is a level error; and an unbounded
  quantifier over a tuple, `\A <<x, y>> : P`, is a parse error.
- A value kept with a lazy one in the current state alone is not copied
  with the state (#145): `walk` is back within 2% of 0.32.3, from 4%.

2026-12-22 0.33.2:

- A state-level definition read from compiled code, in a lazy function or
  a filter, kept its value from another state: while Init assigned the
  state, or under a prime the interpreter evaluates. Initial states were
  lost, invariant violations missed, and an action property was reported
  violated that holds (Specular MC-9, MC-10). A kept value is now of the
  state it was found in; the memo of lazy functions keeps a value by the
  same rule as an operator's argument.
- LongestCommonPrefix, ReplaceAllSubSeqs with an empty pattern, and
  CSVWrite's widths cut or counted a non-ASCII character by its bytes:
  they work on characters, as TLC (Specular CR-6).
- Under symmetry, a liveness violation with fairness could be missed: the
  check, generating a state's successors again, took a fingerprint kept
  for a value that had been freed (Specular MC-4).
- An error in an action constraint prints its call stack as TLC's
  (Specular MC-5).
- IOExec and IOEnvExec of a program that cannot be started stop at
  TLC's error, Java's "Cannot run program", where they gave exit value
  127, as a program that ran (Specular D-34).
- A record written in an ASSUME keeps the order its fields are written
  in, for ToString, ToJson and JsonSerialize, as TLC; it had the order
  of its names in the module, and such an assumption could be found
  false that holds, or true that does not (Specular D-27).
- JsonDeserialize and ndJsonDeserialize read a number past 64 bits, or
  a decimal past them, as 0: it is the low 32 bits of its integer part,
  as TLC's Gson and BigDecimal give it (Specular D-29).
- The configuration's `A <- Num`, Num a definition of an unnamed
  INSTANCE's module, is Num with the instance's substitutions; it was
  Num with none, an error for each constant parameter (Specular CR-5).
- Under symmetry or a view, a temporal property's counterexample could
  name a step by an action that does not take it, in its output and in
  `-dumpTrace`: each step is now named by the action TLC finds replaying
  it (Specular D-26).
- A module in a `-DTLA-Library` jar is read as Java's ZipFile reads it,
  as TLC on its class path: of two entries of one name the last, and
  from a jar with a script in front or an end record's signature in its
  comment, where it was missed or taken from another (Specular D-36).
- With -strict, `0^n` for n of 2^63 or more was 1: it is 0 (Specular
  D-2).
- With -strict or -integers 64, an interval ending at 2^63 - 1 is
  enumerated to its end, where its last step wrapped round to negative
  numbers, and one of more than 2^63 integers is too large, as TLC's
  bound says, where it was counted small (Specular D-3, D-4).
- With -strict, a configuration's numeral past 64 bits is an integer, as
  a module's is; it stopped at Java's NumberFormatException (Specular
  D-5).
- With -strict, a constant INIT or NEXT is a predicate like any other
  (with no variables, Init == TRUE has one state); TLC refuses it, as
  Manyan still does without -strict (Specular D-33).
- A specification is followed into an instance's operator applied to
  arguments (I!In(0), I!Sp(1)), into an operator the configuration
  replaces, and into an operator's argument (Q([][Next]_x)), as TLC.
  I!In(0) /\ [][Next]_x had no initial state and no error; the others
  were refused for want of an initial predicate or next-state relation
  (Specular D-15, D-16, D-17).
- Fairness may be any temporal formula, as in TLC: a conjunct with
  \/, =>, ~ or \E stopped the check (exit 75, "TLC cannot handle the
  fairness condition") (Specular D-18).
- A module whose expression is deeper than the stack (a chain of
  thousands of +) is TLC's StackOverflowError, where it crashed, the host
  process too in a library's 2 MB thread (Specular D-24).
- IOUtils' IOExecTemplate and IOEnvExecTemplate run their command, each
  word Java's String.format of its template, as TLC; their definitions'
  CHOOSE stopped the check. IOSerialize and IODeserialize, which write
  and read TLC's binary values, say that Manyan does not implement them,
  where IOSerialize answered TRUE having written nothing (Specular D-30).
- With -jit on Linux, the generated code is built with no libc of its
  own, nor its headers: the static release executable died (SIGFPE) when
  it loaded the system's newer glibc (#146), and gcc without libc's
  headers now builds it too.
- An instance's parameter substituted for a constant of a module with
  variables takes, in an operator that uses the constant, an argument of
  constant level only, as SANY: I(x)!D was checked, its constant changing
  from state to state (Specular D-22).
- A recursive operator whose argument is primed by UNCHANGED, as a
  subscript ([A]_a, <<A>>_a, WF_a(A)) or by an operator it is passed to
  is SANY's error, as a' is; the module was checked (Specular D-23).
- Manyan never finished reading some modules TLC checks in seconds, such
  as tla-py's translated ones: a definition's level and what it may do
  are found once, where a LET definition's level for a parameter, a
  definition's own level while its parameters were probed, and what a
  group of recursive operators may do were found again along every path.
- The configuration's CONSTANT lines as TLC reads them: a variable on
  either side of <- is refused (x <- G was ignored, A <- x crashed), a
  `[M]` value goes to a definition of M and never to a declared constant,
  and a model value may be a symbol, as <> (Specular D-37).
- JsonSerialize, ndJsonSerialize, ToJson, ToJsonArray and ToJsonObject
  check a value can be written before they write any of it: one that
  could not left the text made so far unfreed, in a library host each
  time.
- After an error under a prime, the behavior to it is rebuilt as TLC
  rebuilds it: a LET definition of Init read a variable as of the prime
  it failed in, and Manyan reported TLC's "Failed to recover the initial
  state" bug where TLC prints the behavior (fuzz_lets).
- With Integers in the spec, an error in +, -, *, ... names TLC's
  Integers class, as TLC applies Naturals' operators by it.
- A step's action label gives the action's arguments on one line, as TLC
  does, where Manyan wrapped them at 80 columns (tla-py).
- A raw NUL byte in a string literal is a character of it, as in TLC;
  it ended the module before.
- manyan-sem: with a constraint, a property that is a conjunction or a
  state predicate could be said to hold though a part of it is violated.
  Each conjunct that is a state predicate, `[]P` or `[][A]_v` is now
  checked on each initial state, state or step found, as TLC checks it;
  only a property that was one `[]P` or `[][A]_v` was
  (`tests/ref/ConstrainedParts`).
- Manyanlib.Types: what a type annotation means, `x : T` as `x \in T`, and
  the theorem that a well-typed expression has its value in its type in
  every model of TLAPS's axioms, where its partial operators are applied
  within their domains (`hasTy_sound`). 80 rows of the type annotation
  standard are stated and typed in Lean (`typedRows`).
- manyan-sem: `(-1)^(2^70)`, `1^(2^70)` and `0^(2^70)` are 1, 1 and 0,
  where it crashed (Lean's runtime refuses so large an exponent).
- manyan-sem proof: each line that says "proved" is built from the theorem
  that proves it, so one no theorem backs does not compile. Two said
  "proved" without one, and now say "not proved": deadlock, of a
  specification with no next-state action, and the loop of a trace whose
  loop index is past its end.
- manyan-sem: a parse error names the token as written (`unexpected \X`,
  not `unexpected Manyanlib.Ref.Tok.sym "\\X"`), and a file or module it
  cannot find or read is an `error:` line, not an uncaught exception.
- manyan-sem proof: each `not proved` of deadlock or a property says why.
- manyan-sem proof: a model that extends a module with `LOCAL`
  definitions is proved as written: flattening renames them apart
  (`N$x`), and each other name means what it does in the module as
  written (`hide_lookup`, `ext_lookupL`). 12 lines of tests/spec gain
  "as written" (Bitwise of the community modules, `modules/extends`,
  `recursive_local_hidden`); `tests/ref/ExtLocal` pins it.
- manyan-sem proof: a configuration's `Op <- Test` where manyan-sem finds
  no value for `Op` (it takes arguments, or `Test` is of a state) is proved
  as written: `Op` an operator constant that means `Test`'s definition
  read in the module as written (`opSubsts?`, `scopeOf_ops`). 21 lines of
  tests/spec gain "as written" (`config/constants`, `substitute_java`,
  `tlc/etest7`, five of ValidationTestSuite's `ConstantRank1`);
  `tests/ref/SubstOpen` pins it.
- manyan-sem proof: an expression that names what flattening defines of an
  instance's substitution, `Q!$c` of `Q == INSTANCE N WITH c <- e`, is
  proved as written, read with `LET Q!$c == e` around it: a refinement
  property `Refines == Q!Spec`, and a specification or invariant of an
  instance's (`wrapLets`, `den_lets`). `tests/ref/RefineMap` pins it.
- lean/: 48 laws of *Specifying Systems* (chapters 8, 14, 16 and 17) proved
  of the definition the proofs rest on (`Manyanlib/Ref/Spec/Laws.lean`).

2026-12-22 0.33.1:

- An action's `\E a \in {}, b \in S` and `\A` evaluate `S` as TLC
  does, and report its error, where the compiled form stopped at the
  empty set and passed (model-checker-hardening #595). With `-strict`,
  `S` is not needed, as before.
- `\A` over a large set in an action, before a conjunct that fails, crashed
  (segmentation fault, exit 139): the generator nests a conjunct for each
  element. Past the stack it is TLC's StackOverflowError with the
  behavior, exit 255; a build whose stack holds it reaches the action's
  own error, as TLC with a larger stack (hardening #643).
- A function applied to `Nat`, `Int` or `SUBSET Int` failed with "the
  value of a variable contains Nat": the memo of lazy functions hashed the
  argument. It is found by equality, as TLC does (hardening #641).
- Under a prime, an operator's argument that reads the state was evaluated
  again at each use, so `SF_v` with `v` a recursive function of
  `L!Fib(L!Fib(step + 10))` used gigabytes. It is kept for the rest of the
  primed evaluation (hardening #644).

2026-12-22 0.33.0:

- Wrong verdicts, fixed; each came without a warning, in the default mode
  too. A specification that binds a name in a `LET` or a parameter is
  worth checking again:
  - A `LET` definition that reads a variable, primed in one place and not
    in another, had one value for both states in some forms: in a
    temporal property (`[]<><<LET a == x + 1 IN a' = a + 1>>_x` was
    violated), or in a step that applies it
    (`LET a == <<x, 0>> IN a'[1] = a[1] + 1`), which lost the states past it.
  - `LET a == x + 1 b == a + 1 IN x \in {1, 2} /\ a > 0 /\ y = b` in
    `Init` gave `b` its first value in each state.
  - A function, or a filter of an infinite set, bound in a `LET`, a
    parameter or an instance was read in the state it was first read in:
    `LET g == [n \in 1..3 |-> n + x] IN g[1]' = g[1] + 1`.
  - A `LET` name or a parameter whose value came from a function's value,
    an instance's substitution, a call computed once or
    `TLCGet("level")` kept its first state's value where primed, and the
    names made from it: `LET a == F[2] IN a' = a + 1`, with
    `F == [n \in 1..3 |-> n + x]`, was false on each step.
  - A function of an instance whose constant stands for an expression of
    the state (`INSTANCE M WITH c <- x`) kept its first state's value.
  - `ENABLED` of the action of a `WF_` or `SF_` in a `LET` of an instance
    took a variable the instance substitutes, primed in the `LET`, for
    another one.
  - The configuration's value for a built-in definition (`Nat = {0, 1}`,
    `Len = 1`) was ignored, and its rows for a definition (`D(1) = 5`)
    gave each call the table of them all; an operator passed as an
    argument ignored both.
  - The configuration's `Crash = FALSE` or `Fair = TRUE` was ignored where
    the definition is an action, an initial predicate, a fairness
    condition or a property, also through an instance (`[Lib] FALSE`);
    and `Live <- [N] Live2` where the specification or a property names
    `I!Live`.
  - A `SYMMETRY` set that maps anything but model values
    (`Permutations({none, 1})`) dropped states. It is the error TLC gives,
    "Symmetry function must have model values as domain and range."
  - The configuration's value for a definition was ignored where its body
    recurses or loops (`Fac = 9`), and in a call with arguments through an
    instance (`G = [Inner] 50`, `I!G(x)`).
  - `Len`, `Tail` and `SubSeq` of a string counted the bytes of UTF-8:
    `Len("é")` was 2. They count as Java does, a character past U+FFFF as
    two; a part that ends within one of those is an error.
  - A `SYMMETRY` set of no more functions than its definition's body has
    arguments, as `{(a :> b @@ b :> a)}`, was applied, where TLC warns
    and applies none: a violation could be missed.
  - A subexpression's name through a function a `LET` defines (`D!:!f!1`)
    named a part of its body, not of `[n \in S |-> e]`; and `!2` of
    `f[a, b]` named `a`, not `<<a, b>>`.
  - With `-strict`, a safety property (`[]P`, `[][A]_v`, a state predicate)
    of a specification with fairness was checked on fair behaviors alone,
    also under a `CONSTRAINT`, an `ACTION_CONSTRAINT` or `-simulate`, which
    may leave none: `[](x < 3)` of a counter kept below 5 passed. There it
    is checked on each state and step found, as without `-strict`.
- With `-strict` and fairness, `[][A]_v` evaluated `A` on a step that
  leaves `v` as it is too, and refused the model where it fails there.
- `I!J` or `I!Q(1)` where the path ends at an `INSTANCE` is the error SANY
  gives, "Operator name I!J is incomplete.": it crashed where evaluated,
  and passed elsewhere.
- A specification's fairness, or the whole of it, from an operator with
  parameters defined in a `LET` (`LET Fair(v) == WF_v(Next) IN Fair(x)`)
  crashed with a `PROPERTY`, or was refused.
- A temporal property that reads a parameter through a `LET`
  (`o(p) == <>((LET h == p IN h) = 9)`, `o(x)`) was refused, its variable
  "undefined".
- `TLCGet("level")` in a fairness condition is the level of the state it
  is asked of, not of the search's end; primed in an `ENABLED` it is 1, as
  in TLC.
- An `AXIOM` is not evaluated, as in TLC: one it cannot evaluate, or a
  false one, ended the check.
- `WF_` or `SF_` of an action named in a `LET` of an instance
  (`LET N1 == Nx(1) IN WF_u(N1)`) was an error, its variable "undefined".
- `-simulate` takes `-depth` and `num=` as TLC does: `-depth 0` or below
  is behaviors of the initial state alone (it was 100 steps, or no
  bound), `-depth -1` or 2147483647 bounds none and reports an error
  with its state alone, as TLC keeps no behavior then, and `num=` below
  1 makes one behavior (0 made them without end, -2 none). A `num=`
  that is no integer is a usage error. (D-48, D-49, D-50.)
- Library: `ManyanOptions.depth_given`, as `seed_given`: a `depth` of 0
  is now 0 steps when given, and Python's `check(depth=0)` with it.
  Rust's `Simulate::depth` is an `Option<u64>`, `None` for 100.
- With workers, a level's claim table holds at most 16 claims a state of
  the level, not of all the states found: after a state of many
  successors, the level of them zeroed and held a table that grew with
  the search, about 11 MB a level and 2.2 GB at 200 levels of 30000
  states (-workers 2), and ran 60 times slower. It is now 177 MB and
  1.3 s.
- With `-coordinator`, a worker that holds batches and says nothing for
  a minute (stopped, or its machine gone without a word) is dropped and
  its batches sent to others, where the check waited for it forever; a
  joined worker whose coordinator's machine is gone without a word says
  the coordinator is gone within about two minutes (D-12).
- A behavior through a state its step cannot make again, as when the
  step read `TLCGet("distinct")`, which has changed since, ends as TLC's
  does: "Failed to recover the initial state from its fingerprint.",
  TLC's bug (2, 4 or 5, as the state is before, from or after the one
  expanded) and exit status 1, with or without `-metadir`. Manyan
  printed the states it kept, and with `-metadir`, where it no longer
  had them, an error of its own.
- A check with workers that joined (`-coordinator`), killed and
  recovered within a level, goes on with the counts as the level began:
  `TLCGet("distinct")`, `"queue"`, `"diameter"` and `"generated"` read
  in an action are those of a check not stopped, where they were the
  counts at the recovery. The checkpoint keeps them, a change of its
  format: one an earlier version wrote is refused.
- A checkpoint of `-metadir` leaves out the states expanded and let go,
  where it held the whole store, those bytes zeros, and recovery wrote
  them back into the store's sparse file: it is smaller by what was let
  go, most of the store in a long check, and recovery leaves those bytes
  unwritten.
- `-timeout SECONDS` and `-memory SIZE` (`500M`, `2G`) end a check that
  would take more, wherever it is, one long evaluation included: it says
  which limit it met and its counts so far, and exits 124 or 125, no
  verdict; its workers end and its files go, but the last checkpoint,
  which `-recover` goes on from. The memory is the search's and its
  workers', what they share counted once and `-metadir`'s files not, and
  `-fpmem`'s fraction is of it. In the bindings: C's
  `ManyanOptions.timeout` and `.memory`, Python's `check(timeout=,
  memory=)`, Rust's `Options::timeout` and `::memory` with
  `Status::Timeout` and `Status::Memory`, and the options in Python's and
  JavaScript's `run`. (#136.)
- Breaking, for programs that use the library:
  - C: `ManyanOptions` has new fields, `depth_given`, `timeout` and
    `memory`; a `depth` of 0 is taken only with `depth_given`. Compile
    again, with designated initializers.
  - Rust: `Simulate::depth` and `Simulate::behaviors` are `Option<u64>`
    (`behaviors: None` for no end, which was 0; `Some(0)` makes one, as
    `num=0`); `Status`, `Error` and `Outcome` are `#[non_exhaustive]`, a
    `match` on them needing a `_` arm; `Options` has new fields: end it
    with `..Options::default()`.
- The Type Annotation Standard ([docs/standards/types.md](docs/standards/types.md)),
  version 0.1, says what `@type:` and `@typeAlias:` comments mean to
  `-typecheck` and `-symbolic`: Apalache 0.63.0's Type System 1.2, the
  type of each operator, and where Manyan differs. `make test-typecheck`
  has a test of each rule, `make fuzz-types` compares Manyan with
  Apalache on random modules.
- `-typecheck` and `-symbolic`, found by those tests: a type error in a
  `LAMBDA`, and an unbounded `CHOOSE <<x, y>> : P`, crashed; a variable or
  constant whose type has type variables took another type at each use,
  so `x = {1} /\ x = {"a"}` passed; an `INSTANCE` in a `LET`, or one that
  substitutes a definition, was refused; an unused `LOCAL` definition of
  another module was checked; the first alias of a name counted, not the
  last. The operators of `Randomization` and `TLCExt` have types.
- Known issues, found while preparing this release:
  - A variable passed to an instance's constant through the instance's
    parameter (`J(v) == INSTANCE M WITH c <- v`, `J(x)`) is accepted, where
    TLC rejects the module: the check goes on with a "constant" that
    changes. Some `RECURSIVE` operators that prime a parameter are
    accepted too.
  - Two model values TLC types by their names (`p_1`, `l_1`) are unequal,
    without the error TLC gives for comparing them.
  - `A <- Num`, where `Num` comes through an unnamed `INSTANCE M WITH
    K <- 7`, stops with "The constant parameter K is not assigned a value",
    where TLC checks the model.
  - An expression of some thousands of operators in a row crashes.
  - The static Linux binary with `-jit` may crash (exit 136, no verdict)
    where the system's glibc is newer than the one it was linked with
    (#146); without `-jit` it does not. Earlier releases do too.
  - Under `SYMMETRY` or a `VIEW`, a temporal property's counterexample may
    name an action that did not take the step it prints; its states and
    the verdict are right.

2026-12-21 0.32.3:

- A specification's operator applied to arguments, or its `LET`, is
  followed into as TLC follows it: `Spec == Init /\ R(x)` with
  `R(v) == [][Next]_v` is checked, where Manyan found no next-state
  relation, and `RTnow(<<x>>)` beside a `[][Next]_v` is TLC's error of
  two next-state relations (exit 151), where Manyan checked on. A step
  is named by its action as TLC names it, and a fairness condition in a
  `LET` is kept.

2026-12-21 0.32.2:

- A `.jar` or `.zip` of `-DTLA-Library` is looked in for modules as a
  directory is, its top-level files only, as TLC finds those of a jar on
  its class path: `CommunityModules-deps.jar` is passed as it is, not
  unzipped first (#135). Only the archive's index and the module are
  read, each module checked by its CRC.
- Rust's `Options::allow_io`, as `-allow-io` (#137), and
  `Options::strict`, as `-strict` (#138). JavaScript's `run` and
  `Model.load` take `-allow-io` in their command line, as the executable
  does.
- `IOExec` and `IOEnvExec` fail where no process can start, as in the
  WebAssembly build, which gave `exitValue |-> 0` as if one had run.
- `--version` prints the version and exits 0, as `-version` does; it
  was an unknown option, exit 255, to tools that ask every checker.

2026-12-21 0.32.1:

- 0.32.0 did not reach crates.io: native Windows' recover test killed its
  `-strict` integers case after the check had ended. The test's model is
  larger; Manyan is as 0.32.0.

2026-12-21 0.32.0:

- Manyanlib: the repository is a Lake package, `manyanlib`, for Lean
  projects that read, evaluate or check TLA⁺ or prove things of its
  meaning: `parseExpr`, `eval`, `load`, `check`, the trusted semantics
  (`Manyanlib.Model`) and the theorems of each answer (`eval_sound`,
  `written_*`); each release carries its build for Lake to download
  (`lean/README.md`). `manyan-sem` is built on it, and builds at the
  root: `.lake/build/bin/manyan-sem`, no longer `lean/.lake/...`. The
  modules are `Manyanlib.Ref.*`, once `Ref.*`.
- An invariant violated while a temporal property is checked through an
  instance with a parameter: the trace's last state was lost ("Attempted
  to fingerprint an operator"), since 0.31.1's finite-counterexample
  check reset the arena the successor was in.
- `-strict`: integers go on past 64 bits, as TLA+'s and manyan-sem's do,
  to 480 bits, past which is TLC's overflow error rather than a wrong
  value: `+`, `-`, `*`, `\div`, `%`, `^` and the comparisons compute
  them, `Nat` and `Int` hold them, sets order them with the others, and
  states, workers, checkpoints and a trace's `#bigint` keep them. A
  numeral past 2^63 - 1 is one. Without `-strict`, TLC's overflow, as
  before.
- `S \cup T`, `S` written as a set of functions, sets or tuples whose
  parts do not compare, fails as TLC's: it looks for each of `T`'s
  elements, sorted, in `S` as written, for equality, so
  `{{0}} \cup {{"a"}}` is "Attempted to check equality of integer 0
  with non-integer: "a"", where Manyan compared "a" with 0 (#134). So
  too where the elements' kinds differ, `T`'s are sought sorted, not as
  written.
- `-strict`: a property's safety parts, `[]P`, `[][A]_v` and a state
  predicate, are checked with the specification's fairness, on the
  state graph as its other parts are, as manyan-sem decides them. Where
  the fairness leaves no behavior that violates one, as in a
  specification that is not machine closed (*Specifying Systems*
  §14.1), it holds; a violation is printed as a temporal property's,
  with a cycle the fairness allows. Without `-strict`, as TLC, they are
  checked without the fairness.
- A temporal property that applies a `RECURSIVE` operator, `ApaFoldSet`
  or `ApaFoldSeqLeft` to a state-level operator argument is checked
  again, as TLC checks it (#132): without `-strict` Manyan evaluated it
  as a constant before the search and failed on the variable. A part of
  a property is evaluated as a constant only when SANY's level and TLC's
  bound on it are both constant, as TLC's `Liveness.astToLive` does.
- An error in a temporal property's later group (error model) is
  reported as in the first, with the expressions TLC was evaluating, or
  as a value it cannot fingerprint, where no earlier group's behavior
  graph has the state; TLC, replaying it, meets no call stack only where
  one has. Before, Manyan reported only the first group's so (#133).
- With `-continue`, the Java stack of a successor TLC cannot compare with
  its copy names `RecordValue.equals` at TLC 7c00e6c's lines (373, 380),
  not an older TLC's (#133).
- As TLC, whether `UNION S` is empty is asked of its sets sorted, so
  `Cardinality([(UNION {{0}, Nat}) -> {}])` and `[(UNION {{0}, Nat}) ->
  {}] = {}` fail as `{0}` and `Nat` do not compare; Manyan gave 0 and
  `TRUE`. `-strict` still gives them (manyan-sem leaves them unknown). A
  set of functions compared names itself in the fingerprint stack trace
  before its parts, as TLC's `equals` does (#133).
- A simulation's counterexample to a temporal property is printed as
  TLC's simulator prints it (its StateTraceResolver): the behavior's
  first states, as many as the lasso found has, stuttering or back to
  the cycle's position by the behavior's own step, its header naming
  the properties those states violate. Before, Manyan printed the lasso
  itself, which `-strict` still does (#133).
- In a simulated behavior (`-simulate`, `-generate`), "Argument mismatch
  in operator application." of a tuple `<<a, b>>` bound to a value of
  another length is printed plainly, as TLC prints its
  TLCRuntimeException there; model checking still prints it as an
  unexpected exception (#133).
- As TLC, an operator passed in and called in `ENABLED` is evaluated in
  the context of the call: an instance's variables it primes are taken
  by name, as those the call primes are. In `I!Try(Op(_)) == ENABLED
  Op(u)`, `LAMBDA y : u' = TRUE /\ y' = FALSE` primes one variable `u`,
  so the `ENABLED` is `FALSE`; before, Manyan substituted the `u` the
  operator writes and found it `TRUE` (#133).
- `-strict`: a string differs from a record, or any function whose
  domain is not `1..Len`, as manyan-sem decides: `"a" = [a |-> 1, b |-> 2]`
  is `FALSE`; only functions on numbers were before.
- With `-continue`, an action property that fails on a value TLC cannot
  fingerprint is reported a second time as TLC reports it: as its
  `FingerprintException`, then only the behavior, before the
  fingerprint stack trace. Before, Manyan printed the first report
  twice.
- The fingerprint stack trace of a property `[]A` that fails on an
  initial state includes the `A` of `[]A`, as TLC's does.
- `-strict`: a later `FALSE` decides `/\`, and a later `TRUE` `\/` and
  `=>`, after an operand that fails as well as after one of another
  kind, nested or not: `(0 /\ 1) /\ FALSE` and `(1 \div 0 = 1) /\ FALSE`
  are `FALSE`, as manyan-sem decides. With nothing later to decide it,
  TLC's error, as before.
- As TLC, from the FuzzTLA findings against other checkers: an
  invariant's `\A a \in {}, b \in S : P` evaluates `S` too (tla-rs-009);
  a property's `\A q \in S : P` is split whenever `S` evaluates without
  a state, whatever its level (tlx-011); the constant operands of `<=>`
  in a property are not evaluated as the search starts (tlx-012);
  `[](~<>P)` false on a state stops the search before an invariant's
  violation or error on a later state, and after an invariant's error
  on a successor of an initial state is printed too (warpspec-007); the
  negation of `IF p THEN A ELSE B` in a property is `(~p \/ ~A) /\ (p \/
  ~B)`, so `B` is evaluated on an initial state where `p` holds
  (tla-rs-006); and the call stack of an error has the frames of `S` in
  `x \in S`, `S` a set written as one or a union with one (irontla-014),
  of `Init` for a state-level property that fails on an initial state
  (irontla-002), and of the operator's body for an argument that fails
  only where the body needs it (everystate-007, tlx-014).
- As SANY, `f[x \in S]`, `f[<<x>> \in S]` and `[<< <<A>>_v >> ...] >>
  \in S` are parse errors (sany-004); with `-strict` they parse as TLA⁺
  reads them.
- `-strict`: a `LOCAL` definition of an operator declared `RECURSIVE` is
  hidden from a module that extends or instantiates its module, as
  `LOCAL` says; SANY, and Manyan by default, export it.
- `-strict`: a specification of no variables whose initial predicate is
  `TRUE`, or has none, has one initial state, the empty one, as TLA⁺'s
  `TRUE` holds of it; TLC, and Manyan by default, drop the `TRUE` and
  find no state.
- `-strict`: `BagIn(e, B)` is `e \in DOMAIN B`, as Bags defines it, so
  `BagIn(2, 2 :> -1)` is `TRUE`; TLC, and Manyan by default, ask for a
  count above 0.

2026-12-20 0.31.1:

- More of `make fuzz-grid`, as TLC: membership in a set written as one,
  which TLC has not sorted, compares each element in turn, as written,
  for equality, in `S \cap T`, `S \ T`, `S \subseteq T`, `S \cup T`,
  `x \in Seq(S)` and applying or an `EXCEPT` of `[x \in S |-> e]`, so
  the error names TLC's pair and says "check equality"; `Nat`, `Int`,
  `STRING` and `Seq(S)` ordered with another value are "overridden
  values", and a set ordered before one is compared, not checked for
  equality; `PrintT` of `{x \in S : P}` over a non-set fails as TLC's;
  and `[x \in 1..0 |-> e]` keeps its integer domain, so `.a` of it is
  the "integer domain" error. What remains is listed in the manual.
- An `EXCEPT` of `[x \in S |-> e]`, `S` an interval, at a key that is
  not an integer fails as TLC's; over `1..0` Manyan warned and went on.
- A liveness error in a property's group (error model) after the first
  is reported as TLC reports it, the error with the behavior and no
  expressions, not as a value TLC cannot fingerprint (the behavior
  alone).
- More under `-strict`, from `make fuzz-grid`'s gaps, as manyan-sem
  decides them where TLC fails: a string differs from a function on
  numbers other than `1..Len` (`"a" = <<>>` is `FALSE`, `{"a", <<>>}` a
  set of two); a later `FALSE` decides `/\` and a later `TRUE` `\/` and
  `=>` whatever the operand before it (`0 /\ FALSE` is `FALSE`); a finite
  set differs from `Nat`, `Int`, `STRING` and `Seq(S)` (`{} = Nat` is
  `FALSE`, `{{}, Nat}` a set of two); and integers are of 64 bits, as
  with `-integers 64`.

2026-12-20 0.31.0:

- `-strict`: Manyan answers as TLC and SANY do, and with `-strict` as
  TLA⁺ defines it, as manyan-sem decides, where they differ. The
  departures from TLC that earlier releases made by default are now
  behind it: an empty bound first, `@'`, `UNCHANGED e` in `ENABLED`,
  `ENABLED` in an instance (§17.8), a `[][Next]_v` that leaves out a
  variable (exit 151 only with `-strict`; by default TLC's warning), a
  lasso back into its first state, properties TLC's tableau rejects, a
  temporal formula's constant parts, `<=>` of temporal formulas, tuple
  binders, `{y \in S /\ P}`, `>>_` in a bound tuple, a label in an
  `EXCEPT`, and a literal-bodied operator passed to `BagOfAll` or
  `SortSeq`. The manual's "TLA⁺ or TLC: -strict" lists each. Each test of
  TLA⁺'s answer runs with `-strict`, and its `_tlc` twin with TLC's.
- More under `-strict`, from the deviations
  [tla-ts](https://github.com/aidenybai/tla-ts) records from TLC, SANY
  and tlapm, made generic: by default SANY's errors for
  `{a \in S : x \in T}`, `{a, e \in S}` and `{<<a, b>> \in S}`, for a
  `LET` in a function definition's bound, and for an `INSTANCE`
  substitution `<= <- G` (SANY looks it up as spelled, so it misses
  `\leq`); TLC's error for an instance's constant substituted by a
  temporal formula used as a `SPECIFICATION` or `PROPERTY` conjunct; and
  TLC's values: errors for `DOMAIN "ab"` and `Seq({})`, and `-4` for
  `7 \div -2`. With `-strict`, as *Specifying Systems* gives them:
  `1..2`, `{<<>>}`, and no value (an error).
- By default `CHOOSE <<a, b>> \in S` and a function `[<<a, b>> \in S |-> e]`
  applied take a function on `1..2` in `S` for the pair it equals, as TLC
  does; `\E` and `\A` stay TLC's error.
- `make fuzz-grid` applies each operator of the standard modules to each
  kind of value, and compares Manyan with TLC, and `-strict` with
  manyan-sem. As TLC, from what it found: an interval in a comparison's
  error is printed by its elements (`{1, 2}`), `Permutations` of other
  than a finite set has TLC's own error, `SUBSET <<>>` is `{{}}`, and a
  field of a function over an interval is the "integer domain" error.
  What remains is listed in the manual.
- `-symbolic` refuses `\E S \in SUBSET T` with `T` of more than 24
  elements again, as Apalache does; 0.30.1 checked it explicitly.
- A second check in one process (the library, the Python and Rust
  bindings) starts from a clean state: three values 0.30.1 added, and
  `-strict`, were kept from the first.
- A non-Boolean operand of `/\`, `\/`, `=>` or an `IF`'s condition is named
  by TLC's kind string ("a tuple", "a set of the form i..j"), where Manyan
  said "a function" or "a set".

Fixes for the open `manyan` findings of
[model-checker-hardening](https://github.com/tlaplus/model-checker-hardening),
each agreeing with TLC on its table of variants:

- A property TLC checks with its tableau that the initial state already
  falsifies, as `IF x = 1 THEN [](...) ELSE FALSE`, is reported violated
  with its one-state counterexample (exit 12), before an error evaluating
  it in a later state, where Manyan reported the error (manyan-030).
- A state value `[D -> {v}]` over a `D` TLC cannot enumerate, as
  `[Int -> {3}]`, which TLC takes for finite, is printed as written and
  reported as a value TLC cannot fingerprint (exit 75), where Manyan
  reported an unexpected exception (manyan-031).
- A property whose `IF` condition reads a variable through a definition
  that fails, as `VariantFilter("A", {Variant("A", x), 1})[1]`, reports
  TLC's error, where Manyan crashed (manyan-032).

2026-12-19 0.30.1:

Fixes for the open `manyan` findings of
[model-checker-hardening](https://github.com/tlaplus/model-checker-hardening),
each agreeing with TLC on its table of variants:

- A guard after a choice is evaluated for each branch, as TLC does: in
  `(x = 0 \/ <<1>>[2] = 1) /\ x = 7 /\ x' = x + 1`, and through a
  recursive operator of the form `base \/ step`, the error of the later
  disjunct is reported where Manyan found the action disabled
  (manyan-023).
- A function definition applied, `LET r[t \in S] == e IN r[a]`, has its
  domain computed as TLC computes the function, lazily and before `a`:
  a function constructor in `S`, as `Variant(tag, v)`, is not computed
  in full, and an undefined `v` no longer fails where TLC passes
  (manyan-022).
- `\E s \in SUBSET S` with `S` of more than 24 elements takes the
  subsets one at a time, in TLC's order, in an action and in a formula:
  Manyan refused such an `S` ("too many elements", or "Overflow" from
  31). All 2^27 subsets of `1..27` take 4 MB and 6 s. Rebuilding a trace
  through an action of more than `-maxSetSize` successors fails as TLC's
  does, "Too many possible next states for the last state in the trace."
  (manyan-029).
- A temporal property TLC checks with its tableau, as `[][]P`, is
  reported violated where TLC's search would have stopped at it, before
  an evaluation error in a later state; and where the state that fails
  violates it, as TLC prints it, between the error and the error again
  (manyan-028).

manyan-027 (an error in a bound after an empty one) stays as decided in
0.30.0: `\A a \in {}, b \in S : P` is `TRUE` whatever `S` is, as its
definition says and `manyan-sem` decides; the manual lists it.

The findings filed against the other checkers, 148 of them, run against
Manyan and TLC: Manyan's output is now TLC's on each, but where the
finding shows TLC wrong or the behavior is decided. That found:

- An action property that fails to evaluate on a value TLC cannot
  fingerprint has TLC's fingerprint stack trace, from the property
  evaluated again on the step, not the innermost expression alone.
- A temporal property's predicate that fails on an initial state is
  evaluated again on the other initial states as TLC replays them, the
  error of the last reported.
- A function constructor applied in an action, `[i \in S |-> e][a]`,
  with `e` no action, is applied as a value as TLC applies it: an `a`
  outside `S` is reported without a location.
- A labeled conjunct of a property is located from its label, as SANY
  locates it.

2026-12-18 0.30.0:

- `ref`, the reference semantics in `lean/`, is now `manyan-sem`: the
  binary (`lean/.lake/build/bin/manyan-sem`), the release archives
  (`manyan-sem-X.Y.Z-OS.tar.gz`) and the make targets (`test-sem`,
  `proofs-sem`, `mutants-sem`, `fuzz-sem`). `tests/fuzz.py` takes `sem`
  and `--sem`. Breaking.
- Fixes found by running [Specular](https://github.com/specular-org/Specular)
  on Manyan, with Manyan as its model checker (`docs/specular-guidance.md`):
  - A worker that dies (killed, out of memory) ends the check with
    "a worker stopped" and exit 255, where the search waited for it
    forever, or ended by SIGPIPE with no message.
  - An evaluation error the search finds while workers are at a level
    ends the check at once, not after the workers' part.
  - Workers expand a level in parts of at least one state: after a level
    of many successors to a state, the next was woken on forever.
  - A worker that joins (`-join`) after the others left is given states.
    A step that runs a program or reads or writes a file is the
    coordinator's to expand, on its machine.
  - A state `PickSuccessor` marks explored is seen, whichever process
    finds a step to it.
  - `TLCGet("config").worker` is the `-workers` asked, as TLC's, also in
    a joined worker and where Manyan uses fewer processes.
  - An invariant that sets a `TLCSet` register is checked once a state
    with workers: a state given back could count it twice.
  - Checkpoints keep `TLCSet`'s registers, the `_POSSIBLE` counts, the
    states expanded and `-coverage`'s counts. One process recovers a
    workers' store whole. A check that fails after a checkpoint, as one
    that cannot write the next (a full disk, a `gzip` that stopped),
    keeps it and says `-recover` goes on from it.
  - `-fpmem` is kept with workers on levels they do not expand.
  - With workers, a level after one of few states and many successors
    costs memory by the states found: 30000 states took 2.3 GB and 19 s.
  - Workers whose results fill the memory they have (32 MB a worker on
    a 4 GB Windows machine) give the search Init's slices left and, with
    `-coverage`, their counts, where they stopped the check.
  - A `-metadir` disk that fills ends the check with a message and exit
    255, its files removed, where a bus error killed it silently. A
    checkpoint whose counts are damaged is refused, not read past what
    was allocated. `-jit` no longer aborts when its file cannot be
    flushed.
  - SIGINT, SIGTERM and SIGHUP stop the workers and a `-jit` build
    (the compiler's own processes too) and remove the run's files but
    the last checkpoint, as the check ends.
  - A worker that joins (`-join`) exits 255 when its coordinator is gone
    before the check ends, and 0 only once told it ended; it reads
    `TLCGet("duration")` by the coordinator's clock. A peer of another
    byte order is turned away, and a coordinator out of files to take
    workers with warns instead of spinning.
  - `-simulate` refuses `-recover` and warns that it writes no checkpoint.
  - Exit status 1, TLC's own, is in the manual's table.
  - `-jit`: a compiled `CHOOSE` or filter over a tuple of names leaves
    out what does not fit, as interpreted. The compiler it runs holds no
    worker's pipe, so a check no longer waits for it to end.
- `-dumpTrace` and its format in any case, as TLC reads them.
- From an audit of *Specifying Systems* against Manyan and `manyan-sem`
  (its cases in `tests/spec/book`):
  - `ENABLED` in an instance means what 17.8 defines: `I!D` is `D` with
    `N`'s definitions expanded, and a primed variable of `N` is the
    `ENABLED`'s own only where `N` writes the prime. A prime an operator
    passed in from outside adds is not `N`'s, and an argument written in
    `N` that reaches an `ENABLED` through an operator is. TLC takes the
    variable by name and differs on both (`tlc/test57`).
  - `INSTANCE S`, where `S` is a submodule of a module `EXTENDS` brings,
    finds it (17.5.7), as TLC does.
- `manyan-sem` checks what the book forbids, as SANY does, and answers
  for no such module: two operators whose precedence ranges overlap
  (Table 6), prefix ones too (`ENABLED A \cup B`, `[] A = B`); a string
  escape other than `\" \\ \t \n \f \r`; `EXTENDS` after a module's
  first statement; `LOCAL` on anything but a definition or an instance;
  two submodules of one name; a module without its `====`; `@` bound;
  an `INSTANCE` that substitutes what `N` does not declare, twice, or
  leaves one with no name in scope, or substitutes for a nonconstant
  `N`'s constant an expression that is not constant, or for its
  variable one that is primed (17.5.5); and a definition not
  level-correct (17.2): a prime of an action, `[]` or `<>` of an action
  but in `[][A]_v` and `<><<A>>_v`, a primed `WF`/`SF` subscript, an
  action and a temporal formula under one operator. `make test-sem`
  reads SANY's 14457 parser cases (`tests/ref_sany.py`); those it reads
  otherwise are listed with why (`tests/ref/sany_differs`): Unicode,
  proofs, `A * -B`, which the book allows and SANY does not
  ([tlaplus#893](https://github.com/tlaplus/tlaplus/issues/893)).
- `manyan-sem`: `ENABLED` is over all states (16.2.3); a deadlock is
  checked against each `[][A]_v` of the specification (8.2); a decimal
  number is unknown, not a guess. Where it rejects a module TLC checks,
  `<>(1 * x' = 2)` (`<>` of an action, which TLC's Naturals hides by a
  `*` that uses neither operand), and where Manyan keeps TLC's values
  over the book's (`\div` by a negative, strings as tuples, `Seq({})`),
  the manual says so.
- `make test-jit` checks `tests/spec` with `-jit` loaded at once, and
  `make test-worker-death` how a check with workers ends.

2026-12-17 0.29.3:

- Tuple binders mean what Specifying Systems 16.1 defines. `\A`, `\E`,
  `CHOOSE` and a filter over `<<a, b>> \in S` range over the pairs of
  `S`: a tuple of another length or a record is left out, where TLC
  fails. In `{e : <<a, b>> \in S}` and `[<<a, b>> \in S |-> e]` such an
  element leaves `a` and `b` unspecified, and an `e` that names neither
  has its value. A compiled `CHOOSE` or filter whose body names no part
  kept such an element. Whether an n-field record equals an n-tuple TLA+
  leaves open: there Manyan gives TLC's error. `ref` agrees.
- TLC's warning that a variable was changed while `UNCHANGED` names it,
  in a step and in `ENABLED`, as TLC 1.8.0 prints it.
- TLCExt has no `Trace`, as TLC since 3ebc60c (2026-12-12): a spec that
  names it fails as in TLC ("Unknown operator"). A history variable names
  a behavior's states. Breaking.
- Four specs TLC or SANY reject are checked as TLA+ defines them, as
  `ref` proves (#131): a labeled `[][A]_v`, `[](WF /\ WF)`, a `RECURSIVE`
  call in a temporal formula passed an operator that reads a variable,
  and a label inside `EXCEPT`.
- A definition TLC takes for a constant through Naturals' `a * b ==
  TRUE` no longer crashes Manyan where it builds a function or filter
  that reads the state (exit 139, a FuzzTLA finding).
- An invariant `A /\ B` whose `B` fails with an error once `A` holds
  reports that error, as TLC; Manyan took it as holding (a FuzzTLA
  finding).
- ref: a recursive operator's call and a state set built through one are
  proved, with no side condition on the operator; a recursive set no
  finite expansion fixes is answered unknown.
- The spec runner's TLC oracle passes every test again: a test may give
  TLC's one-worker options on an `oracle options:` line.

2026-12-16 0.29.2:

- An invariant, action or fold with a `LAMBDA` that reads the state is
  evaluated in each state: 0.26.0 to 0.29.1 could keep its first value
  and report no error where TLC finds a violation (`SelectSeq(s, LAMBDA
  b : b # x)` beside a conjunct reading the state).
- Liveness under `SYMMETRY` or a `VIEW` prints the states TLC prints, and
  a fairness condition is met only by a step its cycle actually takes.
- A labeled part of a `PROPERTY` is checked whole, as TLC splits no
  property under a label: `lbl :: (LET A == x IN FALSE)` is violated by
  the initial state, not "trivially false".
- An error while expanding an operator called in a temporal property is
  TLC's "cannot handle the temporal formula", at the outermost call.
- `\A a \in {}, b \in S : P` is `TRUE`, `\E` `FALSE` and
  `{e : a \in {}, b \in S}` empty whatever `S` is, as their definitions
  say; TLC evaluates `S` first and reports its error. Decided, with
  `ref` (docs/manual.md).
- As TLC 5e4bb0c's test models: `IsFiniteSet` of sets made of `Seq({})`,
  sorting values TLC cannot compare, `AssertError`'s message, `TLCFP`'s
  name, and `[<<a, b>> \in S |-> e]` on a tuple of another length.
- The lint suite requires every error SANY gives (14681 tests); GCC
  builds without warnings at -O2.
- `ref`: a module SANY rejects (a name defined, declared or bound twice,
  a name used before it is defined) is an error, where `ref` gave
  verdicts; it answers unknown where flattening an instance would read a
  name in the wrong scope. A `RECURSIVE` operator means what TLA+ 2
  defines: the values finite expansion fixes.
- `ref proof`: invariants, properties, deadlock, assumptions and trace
  verdicts are proved of the module as written, `INSTANCE`, substitutions
  and overrides included, not only of its flattening.
- The oracle is TLC 1.8.0 at 7c00e6c, the v1.8.0 release's jar rebuilt
  again; `TLCGet("revision")` is 7c00e6c's. Nothing Manyan prints changes.
- `MANYAN_LAYOUT=lower` (opt-in) lowers a `\A` whose body generates;
  docs/layout.md records what tiger-tla's speed suggests for it.

2026-12-16 0.29.1:

- `-metadir`: the table that finds the values states share stays in a
  sixteenth of the memory, and a value met past it is kept whole with
  its state, in the store's file; the values themselves were already in
  a file of the run. A model's distinct values no longer bound what
  `-metadir` checks (docs/manual.md, `-metadir`).
- `ref proof` prints each line of `ref trace`, `ref validate` and
  `ref next`, and each value read on standard input (`-values`), as a
  Lean theorem that it is TLA⁺'s meaning in every model of TLAPS's
  axioms; a lasso's lines are proved too.
- The verdict theorems of `ref proof` hold in every model of TLAPS's
  axioms, with no premise on the constants' values, and include a line
  for each assumption `ref model` checks.
- `ref validate`: a state fits a trace's when the values are equal (=),
  however they are written.
- `ref`: a module that extends or instantiates itself is undefined, where
  `ref` used to loop.

2026-12-15 0.29.0:

- Workers on other machines: `manyan SPEC -coordinator PORT` checks with
  every `manyan -join HOST:PORT [-workers N]` that joins it, sending each
  the modules, configuration, data files and options, so a worker needs
  no copy of the spec. The coordinator keeps the one set of fingerprints,
  checks each state a worker sends, and merges in order: the report is
  the one process's. Workers may join and leave during a check;
  `-checkpoint` and `-recover` work with them (a checkpoint recovers only
  in the mode it was written in). Temporal properties, `-coverage`,
  `-dump`, `-dfid`, `-validateTrace`, `-simulate` and `-symbolic` check on
  the coordinator alone, with a warning. On MCBoulanger, four joined
  workers on one machine take 13.9 s, `-workers 4` 12.8 s (docs/manual.md,
  "Workers on other machines").
- The output specification (docs/standards/output.md) decides what
  Manyan prints: the expected outputs of the tests are Manyan's, and TLC
  or Apalache as oracle must agree with each, but where a test's semantics
  line says the oracle is wrong, where it must differ.
- The oracle is TLC 1.8.0 at 5e4bb0c, the v1.8.0 release's jar rebuilt
  again; `TLCGet("revision")` is 5e4bb0c's. Manyan follows its fixes:
  - a function kept unevaluated (`[i \in UNION {1..2} |-> x = 0]`, a
    domain TLC does not enumerate at once) is evaluated in the state it
    was made in, as tlaplus#1532: one a state holds, out of a VIEW, was
    evaluated in later states, giving a wrong trace, or crashed Manyan
    where there was none; `F'[1]` within ENABLED, F's body read in the
    current state, was FALSE where it holds;
  - a filter over tuples TLC computes at once, `{<<a, b>> \in S : P}`,
    leaves out a tuple of another length, as TLA+ (and `ref`) has it,
    where it was an error; a value that is no tuple is still TLC's error,
    now located at the filter.
- The reference semantics (`lean/`): a model value is no value of another
  kind, as TLC has it; sets of records and products of constant level are
  built once, not in each state.

2026-12-15 0.28.0:

- Fixed layouts, behind `MANYAN_LAYOUT` (off by default; docs/layout.md):
  each variable's layout is taken from the invariants (`x \in S`), states
  are stored packed in it, and actions, constraints, invariants and action
  properties are lowered to code on the packed words, the engine computing
  what does not lower. `MANYAN_LAYOUT=compare` checks every lowered
  action's successors against the engine's; on the staged tlaplus/Examples
  models none differs, and `lower` reports what the engine reports. It is
  not yet faster in general (PaxosCommit 5% fewer cycles, MCBoulanger 10%
  more); docs/layout.md says what is left.
- An action's `\A` whose body is a choice (`\A v \in S : \E Q \in
  Quorum : P(Q, v)`, as byzpaxos PConProof) runs its body for each
  binding with the first binding's `\E` still open; the later bindings
  gave its names back changed, so its next choice was tried on another
  binding's values. The guard could hold or fail where TLC's does not:
  PConProof generated 114,710,661 states where TLC generates
  115,774,725, the states found the same; a spec could have been given
  a step TLC does not take, or lost one. Wrong since 0.25.0.
- With `-workers`, the successors after a state's printed output (Print,
  PrintT) in a worker's results were read misaligned when the output was
  not a multiple of 4 bytes, undefined behaviour in C; they are padded now
  (caught by Safe-C).
- The reference semantics (`lean/`): sets, `\in`, `SUBSET`, `[S -> T]`
  and comparisons of values of one shape by order, constant-level
  definitions evaluated once, and actions' states enumerated through a
  table of definitions: faster on the reference tests.

2026-12-14 0.27.0:

- `-jit`: once a check has run about twice as long as compiling would
  take, the checks, guards and actions are compiled to native code with
  the system's C compiler (`cc`, or `MANYAN_JIT_CC`) and loaded; the check
  goes on while it compiles, and code the same for many parts of a spec
  (one per process, say) is compiled once. With `-workers`, the workers
  run it too. The report is the same; a short check compiles nothing.
  Without a compiler, or on Windows without Cygwin and WebAssembly, Manyan
  warns and checks as without it. On the tlaplus/Examples models with one
  worker, `-jit` takes 9.9% less CPU in all (MCBoulanger 32.1 -> 26.1 s,
  PaxosCommit 14.0 -> 11.4 s).
- With `-workers`, the workers expand states with the compiled forms, as
  one worker does: on the tlaplus/Examples models with `-workers 4`, 24%
  less CPU and 14% less time in all (SlushMedium 27.8 -> 16.9 s,
  PaxosCommit 14.3 -> 8.3 s).
- The reference semantics (`lean/`): more of TLA+ in the fragment its
  proofs cover (set expressions in `=`, LET, primes, `[S -> T]`, UNION,
  operator parameters), `-DTLA-Library`, LOCAL INSTANCE hidden from
  modules that extend, and a faster compiled evaluator and tableau.
- The oracle is TLC 1.8.0 at 5b5eae3, the v1.8.0 release's jar rebuilt
  again (a change of its USE.md alone); `TLCGet("revision")` is 5b5eae3's.
- A SPECIFICATION with `TRUE` or `FALSE` written as a conjunct is read as
  TLC reads it: `TRUE` dropped, `FALSE` TLC's error "The spec is trivially
  false"; before, `FALSE` gave no state and no error. A SPECIFICATION that
  is itself a constant is TLC's error "The value of Spec is equal to ...".

2026-12-13 0.26.2:

- Faster checking with one worker: much more of a spec runs compiled
  (refinement mappings and calls through instances, recursive operators,
  CHOOSE, set enumerations, filters and maps, `\cup`, `\cap`, `\`,
  `\subseteq`, CASE, LET, sequence operators, `%` and `\div`); a stored
  value is decoded once per expansion; invariant conjuncts and action
  properties that read only unchanged variables are not checked again;
  guards that cannot hold skip their action at once; hashes under
  SYMMETRY are kept per value. On the tlaplus/Examples models,
  MCPaxosSmall takes about a fifth of 0.26.0's instructions,
  MCCheckpointCoordination about a third, SlushMedium and MCBoulanger
  about three fifths. Every staged Examples model reports what 0.26.0
  reports.
- The oracle is TLC 1.8.0 at 3ebc60c, the v1.8.0 release's jar now, which
  removes `TLCExt!Trace`; Manyan's `TLCExt` still has `Trace`.
  `TLCGet("revision")` is 3ebc60c's.
- The version files say 0.26.2 again: 0.26.0 was released from a branch.

2026-12-13 0.26.1:

- 0.26.2's speedups, on PyPI only: the release run stopped when TLC's
  v1.8.0 jar was rebuilt under the same tag, before the other channels.

2026-12-12 0.26.0:

- `-validateTrace` reads a string of the trace as the model value of that
  name where the spec has one, in a set and in a function's domain and
  range too: before, only where the state held that model value, so a
  trace's model values in a `#map` or `#set` matched none. A string is
  still a string where the state has one there.
- The Rust crate's `Options` take `validate_trace`, as `-validateTrace`:
  a struct literal naming every field names it too.
- Released from branch release-0.26.0, v0.25.3 with this change alone;
  the version files here still say 0.25.3 until the next release.

2026-12-12 0.25.3:

- With `-workers`, a level of more new states than the workers can note
  at once (2^26) is shared out in parts that fit. Before, the workers
  gave back every state of the level past that point, and one process
  expanded the rest of the level: a check of over 100M states a level
  ran on one core from then on. The warnings that link the manual now
  link https://manyan.julin.ai/manual/workers/.

2026-12-12 0.25.2:

- A constant definition that TLC bounds above constant level is computed
  once only where it can be without a state, as TLC computes it as it
  starts; else at each use. 0.25.1 computed one such as
  `Small == x * (IF ENABLED Next THEN 2 ELSE 1) < 4` (of constant level by
  Naturals' `a * b == TRUE`, as SANY has it) in the first state and kept
  that value in every other, so a constraint or invariant reading it
  through ENABLED could miss a violation or a state.

2026-12-12 0.25.1:

- A set built from a set of records or a product larger than
  `-maxSetSize` (1000000 by default) is checked by its elements again, as
  TLC: a constraint or filter over it no longer fails with "too many
  elements" (CoffeeCan1000Beans, 501500 states, failed in 0.25.0).
- A constant definition that TLC bounds above constant level, because it
  uses a name of a state variable, is computed once again where it has no
  effect; one with `Print` or `TLCGet` is computed at each use, as TLC
  (MCLeastCircularSubstringMedium took 186 s in 0.25.0, 1.4 s again).

2026-12-12 0.25.0:

- faster checking, of the same states with the same checks: actions,
  invariants, constraints, action guards and liveness atoms are compiled
  the first time they are checked, each part the interpreter's where it is
  not compiled or where evaluating it fails, so a failure is reported as
  before. Actions generate their successors compiled; each successor is
  fingerprinted as it is found, and one already seen is looked up before
  the constraints are evaluated, where there is no action constraint,
  VIEW or symmetry. A definition of state level and no effect is computed
  once per state, a pure lazy function applied again gives the value it
  gave, and two functions of atoms compare as atoms. On the slowest
  tlaplus/Examples models, with one worker, CPU seconds against 0.24.0:
  MCBoulanger 69.0 -> 43.3, MCKVSSafetySmall 35.6 -> 25.2, PaxosCommit
  25.1 -> 17.2, cf1s_folklore 28.7 -> 19.0, BufferedRandomAccessFile
  11.4 -> 6.3, MCCheckpointCoordination 50.9 -> 43.0, SlushMedium
  51.6 -> 44.7, MCPaxosSmall 19.8 -> 18.3; the bench's closure 0.85 ->
  0.48 s, counters 1.10 -> 0.72 s

2026-12-11 0.24.0:

- The `manyan` crate's `Options::simulate` checks random behaviors instead
  of every state, as `-simulate num=N -depth D -seed S` does.
- The oracle is TLC 1.8.0 at 308bdb6, the v1.8.0 release's jar now: as
  it, a record and a tuple, or another function it does not make a record
  of, compare as functions, where both refused to (`[a |-> 1] = <<1, 2>>`
  is `FALSE`, `{<<1, 2>>, [a |-> 1]}` has 2 elements); of one length, the
  record's string keys meet the other's integers, which TLC cannot
  compare. TLC's "Argument mismatch in operator application." of a tuple
  pattern `<<a, b>> \in S` matched with a value that is not such a tuple
  names the pattern's first name on the next line, where it printed `%1`.
  `TLCGet("revision")` is 308bdb6's.
- As TLC, two sets of one form it keeps as written compare by their parts,
  enumerating neither: `[Nat -> {"d1"}] = [Nat -> {"d1"}]`,
  `[n1 : Nat] # [n1 : Int]`, `(STRING \X {"d1"}) = (STRING \X {"d1"})` and
  `SUBSET (1..64) = SUBSET (1..64)` are answered where Manyan failed
  enumerating them or took long; and `[S -> {w}]` has one element whatever
  `S` is (`Cardinality([Nat -> {"d1"}])`, of `[(SUBSET (1..40)) -> {"d1"}]`),
  as does a domain `UNION` of a large set, which TLC asks only whether it
  is empty. Found running TLC's test-model `EmptySetEqAssume`: of its 448
  assumptions Manyan failed 59; 22 are left, 21 of them TLC's error text
  after the first line, which the Standard leaves open.
- With `-workers N`, a check that takes one process all the same
  (`-simulate`, `-dump`, `-coverage` with `SYMMETRY`, `VIEW` or
  `-continue`, a build that cannot fork) warns so on standard error as it
  starts; the manual lists them (Workers, One process).
- With `-workers N`, a worker makes strings no state held before
  (`ToString`, `\o`) itself, in a table the workers share, where it gave
  each such state back and the workers were started again at every level
  that made one: such a spec ran slower with workers than with one. As
  TLC's, strings made while checking are ordered as they are first made,
  by whichever worker makes one first.
- With `-workers N`, a state whose actions or constraints `Print` is
  expanded by a worker, which keeps what it prints for Manyan to print as
  it merges the state, in order; such states were expanded again by
  Manyan alone.
- With `-workers N`, a spec that keeps `TLCSet` registers or reads the
  search's counts (`TLCGet("distinct")`, `"queue"`, `"generated"`,
  `"diameter"`, `"stats"`) is checked by N processes, where every state was
  expanded again by Manyan alone, slower than with one worker. As TLC's,
  each worker has its own registers and `TLCGet("all")` gives the value in
  each of the N, and a worker reads the counts as its level began: what
  such a spec prints depends on N, as it does with TLC.
- A search that runs past a minute prints TLC's `Progress(...)` line each
  minute, where a long check printed nothing until it ended; and once, on
  standard error, if the workers gave back most states.
- With `-workers N`, `-continue`, `-coverage` and `_POSSIBLE` predicates
  are checked by N processes, where they took one: the workers report
  violations as Manyan's own search, in its order, and count coverage and
  `_POSSIBLE` witnesses for Manyan to sum, so the output is the same.
- With `-workers N` and temporal properties, the initial states are
  computed by the workers, where Manyan computed them alone; it evaluates
  the properties on each as it merges them, in order.
- With `-workers N` and temporal properties, a deadlock found past 2^16
  states, in a level the workers expanded, is reported and the check ends,
  where Manyan printed it and then waited for ever: the temporal checks'
  cut at the deadlock gave the workers a job within their level. Found by
  `make fuzz` workers (round 1223).
- As SANY, a `LAMBDA` substituted for an operator of its arity, whose
  body has an error, is given that error alone, not also SANY's "An
  operator must be substituted" error, which a name that fails gets.
  Found by `make fuzz-lint-oracle` (seed 1233).
- As SANY, only a name's definition may be an instance, `I == INSTANCE M`
  or `I(p) == INSTANCE M`: an operator's, `-. a == INSTANCE M`, is a parse
  error at `INSTANCE`, where Manyan took it for an instance. A path that
  names nothing is named, as SANY names it, by all its names, its
  selectors left out (`F!1!lab` is `` `F!lab' ``); and a prefix operator
  nothing defines is located at the operator after a label too. Found by
  `make fuzz-lint-oracle` (seeds 1243, 1244).
- As SANY, a set of records' first field may be `TRUE`, `FALSE`,
  `BOOLEAN` or `STRING`: `[FALSE : S]` is a set of records with the field
  `"FALSE"`, where Manyan failed to parse it. Found by
  `make fuzz-lint-oracle` (seed 1215).
- As SANY, a `RECURSIVE` declaration of a name already defined is not
  added, so the definition after it does not define it: `Symbol ... declared
  in RECURSIVE statement but not defined`, which Manyan left out; and a
  warning found twice at one place is given once, as SANY gives it. Found
  by `make fuzz-lint-oracle` (seed 1241).
- A temporal property's counterexample under a `VIEW` or `SYMMETRY` is
  printed, as TLC prints it, with each state the successor of the one
  before. Manyan printed the state it had kept with that fingerprint,
  which another step may have made first, so a variable the view leaves
  out could show a value the step printed does not give it. (PR 123, by
  Sergey Drozdkov.)

- A module's PlusCal translation is checked as SANY checks it: SANY's
  warning that the algorithm or its translation changed since the one
  was made from the other (4803 to 4805), and that the translator added
  labels or renamed symbols. Where the translator fails on the algorithm
  for an assignment to no variable, or a token it expected and did not
  find (`Expected "begin" but found "{"`, a `;` left out), its error, and
  SANY's warning that the algorithm changed: its checksum after a failure
  is an empty one's, which no recorded one is (fuzz-lint-oracle seed
  1244). Otherwise nothing is said, as the manual notes. An `END
  TRANSLATION` without its `BEGIN` fails as SANY fails, once the
  algorithm is translated: an `ArrayIndexOutOfBoundsException`, a parse
  error (seed 1233).

- A behavior of the initial state alone, as of an error in its step, is
  printed as the state is, not by the `ALIAS`, as TLC prints it. With
  `-continue`, a behavior that fails to print for Java's lack of memory
  is reported as TLC's step reports it, and a step whose replay fails
  outside an `EvalException` ends in TLC's fingerprint error, at the
  replay's call stack, not in the step's error once more. Found by
  `make fuzz-check`.
- As SANY: a parameter or bound name already taken is an error and is not
  bound, so its uses are the other's; a recursive operator defined at a
  wrong LET/IN level is then defined as any other, its conflict with the
  RECURSIVE declaration reported there; and an illegal label's expression
  is left unresolved. Found by `make fuzz-lint-oracle`.
- A PlusCal assignment to what is no variable of the algorithm is the
  translator's unrecoverable error, as SANY prints it: located as pcal
  locates it, in a macro with where it is called, and the algorithm is
  still checked for SANY's warnings. Manyan said nothing.
- As SANY: a theorem's statement may be followed on its line by the next
  unit, a definition or a declaration, where it was a parse error; and an
  operator defined with other parameters than its RECURSIVE declaration
  is looked up by the declaration's and, from its definition on, applied
  with the definition's. A parameter named as its operator is an error
  that goes on, the parameter bound; a label's parameters are matched to
  the bound identifiers themselves, not their names. Where TLA+'s
  grouping of `{a \in S}` or `{a \in S, ...}` is a parse error, SANY's
  `a \in (S)` is taken, so `{n \in Nat :: n > 2}` parses. Found by
  `make fuzz-lint-oracle`.
- As TLC: an IF in a temporal property whose guard evaluates without a
  state is its branch even when the IF is a state predicate, so
  `(IF FALSE THEN x = 0 ELSE FALSE) /\ <>FALSE => FALSE` is a tautology;
  and an error inside a standard operator's Java method, as a set PrintT
  cannot normalize, is an evaluation error, not one TLC cannot
  fingerprint. Found by FuzzTLA and `make fuzz-lint-oracle`.
- As TLC: with `-continue`, an error in a property on an initial state
  is followed by Init replayed, every initial state generated checked
  again, those before it and those seen twice too. Found by
  `make fuzz-live`.
- As SANY: a LAMBDA parameter named as a symbol in scope is
  multiply-defined, reported at the parameter before the LAMBDA's arity
  errors. Manyan said nothing, and its sanitized build crashed. Found by
  `make fuzz-lint`.
- As SANY: an instance named as an expression is an error that goes on,
  of its arguments' number when it has parameters, or at its name; and a
  substitution may target TRUE, FALSE, BOOLEAN or STRING, an error as it
  resolves, not as it parses. Found by `make fuzz-lint-oracle`.

- A recursion or nesting deeper than the stack the check runs on, as a
  thread of a Rust or Python caller with its 2 MB or less, stops with
  TLC's StackOverflowError, where it crashed the caller: the library
  knows its thread's stack on macOS, glibc Linux and Windows. Parsing an
  expression nested past the stack does too, without -stack.
- A module's semantic errors are reported as SANY reports them, not only
  the first: each unknown name, each wrong number of arguments, each name
  defined again, the arguments of what is in error left alone, and each
  module's errors so far as it is processed. Some kinds still stop the
  report, as the manual says.
- A property whose `CASE` has constant guards, one of them true, or none
  and an `OTHER`, is that arm, as an `IF` is its branch: TLC cannot
  handle it.
- `-typecheck` and `-symbolic` check a module's definitions in Apalache's
  order, those that use no other first, so where several fail, the one
  reported is Apalache's, located as Apalache locates it: from its name to
  the end of its body. Found by FuzzTLA's pbt corpus with `-symbolic`.
  A definition of an instance that gives way to the module's own of its
  name is sorted after that one: tlaplus/Examples' c1cs/APc1cs, whose
  `vars` is defined in both, failed "used before it is defined".
- `-symbolic` takes the TLA+ definition of an operator Manyan computes
  natively but has no symbolic encoding of, as `IsPrefix` (it refused
  tlaplus/Examples' tcp/APtcp); and a function applied outside its domain
  to an integer or Boolean result is any such value, as Apalache leaves
  it, not the value at its last key.
- A label's parameters are checked as SANY checks them, going on past
  each error: every illegal parameter, repeat, missing and extra one, then
  the rest of the module. An error found again at the same place is
  reported once, as SANY reports it. Found by `make fuzz-lint-oracle`.
  So do an unknown `A!B!op`, a LET's RECURSIVE operator left undefined,
  an operator argument of the wrong arity or with selector arguments (then
  SANY's "Argument number N"), a DEF entry or MODULE name that names
  nothing (then "Empty BY" or "Empty USE or HIDE statement." when nothing
  is left), and a definition clashing with a symbol of another kind or
  arity ("Multiply-defined symbol", once its body is resolved).
  And RECURSIVE's errors (a LET's arity check no longer misses a
  definition after another), a HIDE's facts, and a temporal goal's steps.
  A record's field named again, and `{<<a, b>> \in S}` (a tuple taken
  for a binder), are errors as SANY resolves them, in their place among
  the others, not after the module parses; `-fmt`, which does not resolve
  names, formats such a module.
  So do an unknown operator written as a symbol or applied, a step named
  where an expression is wanted, and `<*>` or `<+>` naming a step. A HIDE
  of a number or a string is no error, as SANY checks only applications.
  So do an expression substituted for an operator constant, a built-in
  constant applied (`TRUE(1)`, its arguments left alone), and a recursive
  operator's primed argument, reported, as by SANY, before any other
  level error. A theorem or assumption may be named `TRUE`, `BOOLEAN` and
  so on, as SANY parses it, to the error that it redefines the built-in;
  the name still means the built-in; a variable or constant so named no
  longer crashes the check.
  An instance's substitution errors go on too: a target that is no
  declaration, one substituted twice, and each declaration left
  unsubstituted (an operator constant's too), these in the order of
  SANY's context of the module. So do `[A]` without its subscript and a
  subexpression of what has none. A nested module's errors are its file's,
  printed once, with no "Substitution error" where it is instantiated.
  As SANY, a module may be named by a keyword, `MODULE ELSE`, and so
  instantiated, `I == INSTANCE ELSE`. `[a, b]` parses, to the error of
  `[A]`. A LET that redefines a built-in goes on, as SANY's, the built-in
  standing. A level error of `WF`, `SF`, `[A]_v` or `<<A>>_v` names
  `$WF` and so on, as SANY does, not the prime of its subscript.
  Level errors go on too: an argument's or a bound's level, reported, as
  by SANY, only where the argument or bound is itself level-correct, and
  an action where a temporal formula is wanted. So do a subexpression
  selector's errors (where what it selects has an error of its own,
  SANY's "Subexpression selection failed") and a label's. Every SANY
  case in the lint suite now gets all of SANY's errors. An error is a
  repeat, as in SANY, only with the same code: a co-parameter's level
  error, reading as an argument's, is reported beside it. A function
  named as an operator before it is an error between its bounds' errors
  and its body's, and no "Multiply-defined" one.
- TLC.tla's text is the TLC jar's again, line for line: SANY's warnings
  citing its definitions, as a record field named `TLCGet`, cite the
  lines TLC's own SANY does.
- With `-dump` and `-continue`, an invariant that fails to evaluate no
  longer writes its state's successors as edges twice, where TLC's
  replay of the step fails before it finds them again.
- An operator substituted in an `INSTANCE` is non-Leibniz as SANY finds it,
  through the operators it calls and the instances it calls them through,
  and found when levels are checked, as SANY finds it: Manyan accepted
  `Op <- G` for `G(c) == F(c)`, `F(b) == b'`, and `Op <- I!NonLeibniz`.
  A constant in an assumption or `ASSUME ... PROVE` is at most an action,
  as SANY bounds it: Manyan accepted a temporal formula substituted for it.
- With `-continue -dump`, the successors of a step whose evaluation failed
  are written, as TLC writes them. An initial state of a model without
  invariants is no longer checked against an empty list (an undefined
  pointer offset the sanitizer build reported).
- After an invariant fails to evaluate, Manyan replays the state's step
  as TLC does: with `-continue`, a successor outside the `CONSTRAINT` is
  checked again and the error reported again, with status 75 (Manyan
  printed it once and exited 255); `-dump` writes the siblings the replay
  finds after the failing successor. `-dump` writes a deadlocked state's
  stuttering step where a temporal property is checked, and simulating,
  an error normalizing the initial states is named as TLC names it (an
  `EvalException` for a standard module's operator). With `-dfid` and
  `-continue`, an invariant failing on a successor outside the model
  exits 255, as TLC. Found by `make fuzz-check` and `make fuzz-sim`
  with seed 1210.
- An `EXCEPT` on a function over the empty set with a key that is not a
  number, as `[x EXCEPT !["a"] = 2]` where `x` is `[i \in {} |-> 1]`,
  warns and changes nothing, as TLC, where Manyan failed ("Attempted to
  access tuple at a non integral index"): the key is outside its domain.
  So does one on `<<>>`, where TLC fails. Found by FuzzTLA's gbt corpus.
- `-symbolic` stops with an evaluation error its replay meets, as model
  checking reports it and with its status, where it called the behavior
  its own bug: an invariant that fails in a state the behavior reaches
  (as `Head(<<>>)`), `Init`, a step, or a temporal property on the
  behavior. Found by FuzzTLA's pbt corpus, 17 times in 166 entries.

2026-12-09 0.23.2:

- A property whose `[][A]_v` sits under an `IF` with a constant guard, or
  a `RECURSIVE` operator, is checked: TLC rejects it, as its tableau
  cannot take the action (tlaplus#1389, issue 122). Properties TLC checks
  are split as before.
- A property defined by a recursion that never ends stops with TLC's
  StackOverflowError, exit 255, where Manyan crashed.
- `-symbolic` no longer refuses a `LET` of a community module Apalache
  rewires, as `Folds`' `LET x`, named as a variable of the specification:
  Apalache checks its own module instead.
- `ENABLED UNCHANGED e`, e neither a variable nor a tuple of them, as
  `x + 1`, is computed: where e' reads a variable not yet assigned, the
  rest of the action goes first, and what is still unassigned keeps its
  value. It failed with "identifier x is either undefined", and TLC fails
  with a WF_v(A) message (tlc-012).
- An invariant calling an operator whose body uses a name a state
  variable has, as Functions' `Range(f) == {f[x] : x \in DOMAIN f}`
  beside `VARIABLE x`, is not warned of as constant-level, as TLC does
  not: its bound on the level looks names up among the variables
  (tlc-017).
- A set filter whose predicate fails prints unevaluated, as TLC prints
  it, `{s \in S : <expression ...> }`: an initial state holding one over
  `SUBSET S`, a function or record set or a product is printed, and
  reported as TLC's unable to fingerprint, not as an unexpected
  exception. `UNION` of such a filter is kept unevaluated, as TLC keeps
  it, until the state is fingerprinted or printed (tlc-001).
- Too many elements for `-maxSetSize` in `Init` prints no blank line
  after the error, as TLC prints no positions for it (tlc-006).
- `-symbolic` and `-typecheck` find `Variants` and `Option` as Apalache
  does, with no file beside the specification.
- `-symbolic` checks `x \in S \cup T`, `\cap` and `\`, with S infinite,
  as `Nat \union {-1}`, by the operands, where it stopped.

2026-12-09 0.23.1:

- `UNCHANGED e` and `e' = v` find e's variables through a LET, as TLC
  does: `UNCHANGED (LET y == x IN y)` and `(LET y == x IN y)' = x`, in
  the next-state relation and under ENABLED, failed with "identifier x
  is either undefined" (FuzzTLA's everystate-001, found in Manyan too).
- A record applied outside its domain, as `[a |-> 1]["c"]`, a UNION
  sought in, as `3 \in UNION {1, 2}`, and DOMAIN of a function over an
  overridden set, as `DOMAIN [i \in Nat |-> x] = {}`, are reported as
  TLC reports them: unable to fingerprint, with its stack trace.
- `x \in S \cup T`, S written as a set, seeks x as TLC does in the union
  it makes of S, which it has not sorted: S's elements as written, then
  T's not among them, each compared for equality, so an error names
  the element TLC names (manyan-006's last row).
- A temporal property `\A x \in S : P` over an empty `S` stops the run
  with TLC's `Temporal formula is a tautology (its negation is
  unsatisfiable).`, exit 77, whatever else is checked, where Manyan said
  `The liveness formula is a tautology.`, exit 151 (apalache-temporal-003).
- `{<< <<A>>_v >>} ...` with `\in` after a later `>>` parses: the
  lookahead for a bound tuple counts `>>_` as a closer. SANY does not,
  and rejects it (sany-004); the manual says so.
- `-fmt` keeps the parentheses a set map's body needs when it begins
  with `\in` or `\notin`, as `{(y \in S) : y \in T}`, which without
  them is a filter or no TLA⁺, and those of a CASE arm whose value ends
  in a CASE under CHOOSE, a quantifier, LET or ELSE, which would take
  the arms after it (apalache-printer-006, -009 and -010).
- An assumption whose value is not a Boolean fails to evaluate, as in
  TLC: `TLC expected a boolean value`, a numeral named by its value;
  Manyan reported it false (tlc-004).
- An error in Next while TLC rebuilds the behavior to a violation is a
  `java.lang.RuntimeException` but for TLC's EvalExceptions, as in
  TLC, where Manyan always named EvalException (tlc-024, warpspec-005).
- In a temporal property, a call's level is bounded as TLC bounds it,
  by the body's with the arguments, an operator argument applied there
  by its own body's: `<>Apply(L, 1)` with `L(k) == k * x = 0` is a state
  predicate, not a constant that fails. Through a RECURSIVE operator,
  which TLC does not expand, it fails as in TLC, its own error, exit
  151 (tlc-015).
- A labeled `[]P` or `[][A]_v` in a property is no invariant nor action
  property: as in TLC, its tableau checks it, and rejects a labeled
  `[][A]_v` (tlc-008, -010, -013).
- An error in the bound or body of an `\E` around a temporal formula is
  one TLC cannot handle, whatever the exception, as in TLC (tlc-011).
- After an invariant fails to evaluate on a successor, TLC's worker does
  the state's step again, and so does Manyan: the new successors it finds
  count as distinct and, their invariants holding, as left on the queue;
  an error it meets is the exit status, 75, or 255 for a module's error.
  Outside the CONSTRAINT the failing state is met again, and no state is
  left on the queue, where Manyan counted -1 (tlc-002, -007,
  warpspec-005).
- An initial state that TLC cannot fingerprint counts all the initial
  states as generated, as TLC's functor goes on counting them
  (warpspec-005).
- Memory no longer grows with a quantifier's bound or an interval: an
  `\E` of Next with more bindings than the set size bound is one action,
  not one for each (TLC, out of memory there, splits none); a filter of
  an interval takes its integers in turn, failing past the bound with
  the interval never held whole; two intervals compare by size and low
  end, as TLC's. `\E i \in 1..411248002` in an untaken disjunct, `{x \in
  1..411248002 : TRUE}` and `{1..479001600, 1..5}` took 0.7 to 3.1 GB and
  up to 30 s; now 3 to 330 MB, at once (tlc-005, -006).
- A successor TLC cannot fingerprint that holds a function over an
  infinite domain is one TLC cannot compare as it seeks it again: its
  NullPointerException, or past the initial state its bug(5), as in TLC;
  and such a state, or one with `S \cup T` TLC cannot enumerate, is
  printed as it is defined, where Manyan failed printing it (tlc-021,
  tlaplus#815).
- `-symbolic`: `x \div y` and `x % y` for `y < 0` are one value for each
  `x` and `y`, floored, as in Apalache's solver, where each evaluation
  was a fresh one and `Q = Q` was violated (apalache-bmc-008); a choice
  between a finite set and one kept as defined, such as `[BOOLEAN ->
  BOOLEAN]`, enumerates the latter (apalache-bmc-006); and an element of
  `[D -> R]` with `R` empty is none, a key of `D` not in the domain
  needing no value, where Manyan failed with "No element of an empty
  set" (apalache-bmc-017, -018).
- An initial state that fails to fingerprint, comparing values whose
  evaluation fails, prints TLC's call stack replaying Init, as TLC
  fingerprints each initial state in Init's frame (tlc-001).

2026-12-09 0.23.0:

- With -metadir and several workers, a temporal property's search could
  crash, or hang: the search, expanding a batch as a worker does while
  it waits, took files of a worker's own, which workers it forked later
  shared, each searching in another's stacks.
- -validateTrace takes no step from the trace's last state, which no step
  of the trace leaves: an error in the next-state relation there was
  reported of a trace that is a behavior. `tests/fuzz.py validate` checks
  it against lean/'s reading of random behaviors, some of them changed.
- The oracle is TLC 1.8.0 at ee917f6, the v1.8.0 release's jar now. As
  it, a THEOREM `Spec => P` named as a PROPERTY, where `Spec` is the
  SPECIFICATION, is checked as `P` (`[]P` an invariant named after the
  theorem), as is a definition `Spec => P`; any other theorem named as a
  PROPERTY or an INVARIANT is an error, `The property T is a theorem
  that TLC cannot check.` An `ASSUME ... PROVE` theorem named as a
  PROPERTY crashed Manyan.
- A theorem's or an assumption's name is not defined to the
  configuration, as TLC has it, as an initial predicate, a constraint,
  a view, a postcondition or anything else (but a theorem as above), and
  is nothing to substitute for or with: Manyan took it as a definition.
- An error in a Java method of Naturals names Naturals' class until TLC
  has read Integers, as it does for the trace spec it writes, for
  `-dumpTrace` or as it reports a behavior: with `-noGenerateSpecTE` or
  `-tool`, Manyan named Integers' from the start.
- After a deadlock, the property violated on the path to it is followed
  by the postconditions, as TLC checks them after each error: with
  `-dumpTrace`, the behavior is written again.
- A property's level is as TLC bounds it, a LET's by its definitions
  too: `[](LET A == x' = x IN P)` is a temporal property, not an
  invariant, violated as one, with its stuttering step dumped.
- An initial state TLC cannot fingerprint leaves the `-dump` file as TLC
  began it, unclosed.
- After a successor violates an invariant, the state is still added to
  the temporal checks, as TLC's worker does: an error evaluating them
  there is reported as TLC reports any after the first, where it was.
- The simulator normalizes its initial states, as TLC's does: a set in
  one that cannot be sorted, as `{1, "a"}`, is TLC's unexpected exception.
- A simulated behavior's temporal counterexample prints its states as the
  behavior made them, as TLC does: `SUBSET S` as written.
- `-dump` writes each state as it was made, and its successors as made
  from it, as TLC keeps them: `SUBSET S` carried into a successor is
  written as written, not enumerated.
- `Trace` in the initial predicate of a simulation fails, as TLC's does:
  the state Init is making has no action to record.
- `-dump dot` labels a successor through the ALIAS before TLC has the
  state in its trace: `Trace` fails there, as TLC's does, an
  `_ALIASEvalError` in the label naming TLC's worker count.
- A function over an interval, such as a tuple, compared with one over
  strings fails with TLC's message, which names the first string key.
- A successor TLC can neither fingerprint nor compare is reported as TLC
  reports it. With `-continue`, the error printing the behavior is
  followed by the behavior again and TLC's `FingerprintException`. Past
  the initial states, TLC's own bug message is printed with the state,
  and the run exits with code 1.
- A record changed by EXCEPT no longer names the record it came from in
  a fingerprint stack trace, as TLC's does not; with `-dump` it did.
- An operand of `\cup`, `\cap` or `\` that is not a set prints without
  parentheses, as in TLC.
- `S \cup T` with `S` written as a set literal looks up `T`'s elements by
  equality, as TLC does: a tuple and a function over strings fail with
  TLC's equality message there.
- `{} \cup S` is `S` as it is, as in TLC: an interval stays an interval
  where an error prints it.
- With `-dump`, a value taken from a stored state no longer names the
  expression that made it in an error, as TLC's does not.
- `-dump dot -difftrace` evaluates a successor's ALIAS before the state
  it follows, as TLC does, so what the ALIAS prints comes in TLC's order.

2026-12-08 0.22.0:

- `-validateTrace FILE` (`validate_trace` in ManyanOptions and the
  bindings): trace validation, as MongoDB, Azure CCF and etcd/raft check
  their systems' logs against their specs. FILE holds a trace's states,
  in ndJSON or ITF, each naming some of the variables; the check finds a
  behavior of the spec with those states, or prints the longest prefix of
  the trace one has (exit 12).
- Model-based testing: Python's `manyan.mbt` loads a spec in the process
  and steps it (`Model.initial`, `next`, `eval`), as `manyan.h`'s new
  `manyan_explore`, `manyan_initial`, `manyan_next` and `manyan_eval` do.
  It generates tests as Modelator and Quint do: the shortest behaviors to
  states a predicate holds in (`sample`) and random ones (`simulate`),
  written and read as ITF with Quint's `mbt::` fields. It runs them on the
  system through a driver, offline (`replay`) or stepping the spec and
  the system together (`walk`). JavaScript's `Model`, `replay`, `toItf`
  and `fromItf` do the same in the WebAssembly build.
- `manyan -mcp`: a Model Context Protocol server over standard input and
  output, whose tools check, simulate, validate a trace, generate a test,
  and step a loaded model.
- With `-metadir`, the fingerprints spilled from the table are runs,
  merged as they grow, where one file was rewritten whole at each spill,
  as TLC's DiskFPSet does, in time quadratic in the states when the
  table is far smaller than them: 5.76M states with a table of 32K,
  in 18.3 s where it took 23.8 s, on macOS. A search with `-metadir` holds
  2^31 states, where it held 2^29, and the store 2^38 bytes. With
  workers, each searches a temporal property's product with its search
  fields and stacks in a file of its own: of 823K states, `[]<>P` under
  fairness with four workers in a Linux container of 110 MB without
  swap, in 15.2 s where it took 83.4 s.
- `lean/`: the evaluator's answers are proved for recursive functions to
  functions too, where the body builds them enumerated to a plain kind:
  a tuple, a record or an `EXCEPT`, through `IF` and `LET`
  (`f[x \in {0, 1}] == IF x = 0 THEN <<0>> ELSE <<f[x - 1][1] + 1>>`
  has `f[1][1]` `unknown` or `1`). Functions kept unevaluated that a
  recursive function returns are not yet. `ref model M.tla M.cfg` checks
  a model as TLA⁺ means it, its states enumerated as TLC's, and
  `make test-ref` holds it to what tests/spec expects: its traces, its
  models' verdicts and the values it prints.
- With `-metadir`, and no temporal property, the states expanded leave
  the store's file, as TLC's DiskStateQueue holds only the states still
  to expand: a trace rebuilds them from their fingerprints and
  predecessors, as TLC's does from its trace file. The values states
  share are kept apart from the states, in a file of their own. Of
  bench/counters' 823K states, on macOS, the peak resident memory is 36 MB, where
  it was 59.
- `-integers 64` (`integers` in ManyanOptions and the bindings), for
  checkers of Rust and TypeScript code (#48): integers of 64 bits, where
  TLC's are 32, past which is TLC's overflow error at that bound. The
  output without it is TLC's. A state keeps an integer in as many bytes
  as before, and one past 32 bits in up to ten; its fingerprint takes a
  tag of its own, so 0 and 2^32 are two states.
- A number past 2^31 - 1 in the configuration fails as TLC's,
  `java.lang.NumberFormatException`, where Manyan kept its low 32 bits.
- With `-symbolic`, whose integers are of 64 bits, a numeral past 2^31 - 1
  is read, as Apalache reads it, where it failed as TLC's.
- `x^y` by squaring: `1^2147483647` takes 31 steps, not 2^31, and with
  `-symbolic` a power past 64 bits is an overflow, where it wrapped.

2026-12-06 0.21.1:

- At an error, model checking and simulation write TLC's trace spec,
  `M_TTrace_<seconds>.tla` with its configuration in the same file, and
  print `Trace exploration spec path: ...` where TLC does, with
  `-generateSpecTE`, `-noGenerateSpecTE`, `-noGenerateSpecTEBin` and
  `-teSpecOutDir` as TLC's. Checked as the root module with `-config`,
  it replays the behavior. The behavior TLC writes beside it in Java's
  serialization Manyan writes as `-dumpTrace json` does,
  `M_TTrace_<seconds>.trace.json`, read by the commented-out module with
  `JsonDeserialize`.
- `-loadTrace json FILE` checks only the behavior a `-dumpTrace json` or
  a trace spec wrote, as TLC's, lassos too. A `VIEW` using
  `TLCGet("level")` is evaluated at the level of the state it views, as
  TLC does.
- `-maxSetSize N`: a set of more than N elements, 10^6 without it, fails
  as TLC's does where TLC builds it: `Attempted to construct a set with
  too many elements (>N).`
- `-coverage N` prints TLC's coverage statistics, every N minutes and as
  the check ends, framed line by line with `-tool`: the variables'
  distinct values, the states each action generated and found, and how
  often each part of `Init`, the actions, the invariants, the constraints
  and the implied properties was evaluated, as TLC counts them. Of the
  costs TLC adds as it enumerates values, Manyan counts a function's
  constructor, a set written out and `[S -> T]`; at an error TLC's counts
  include its search for the trace. Off, it costs nothing.
- `-tool`, as TLC's: each message is framed with its code and class,
  `@!@!@STARTMSG 2217:4 @!@!@` to `@!@!@ENDMSG 2217 @!@!@`, which the
  TLA⁺ VSCode extension and the Toolbox read, and a message within
  another's text is framed too, as TLC's exception holds it: an error's
  code is found from its text by TLC's templates. The run's stages, its
  last progress, the optimistic probability of a collision and its times
  are printed as TLC prints them; a simulation's progress takes the
  model checker's form. Without `-tool` the output is as before. The
  library takes it as `ManyanOptions`' `tool`, Python's `check(tool=True)`.
- `-dfid N`, TLC's iterative deepening: depth-first to depth 2, then 3,
  up to N, as TLC's `DFIDModelChecker` does, on the search's state store
  and checks. Its counts, `Starting level` lines, traces of the search's
  stack, `-continue`, `-difftrace` and errors are TLC's, and it refuses
  temporal properties and workers as TLC does. Manyan takes the first
  initial state and successor where TLC picks at random.
- `-terse`: a value TLC keeps unevaluated prints as it is written, as
  `SUBSET {1, 2}`, `[x \in Nat |-> <expression ...>]` or `{x \in S :
  <expression ...> }`, in `Print`, `Assert` and traces, the initial
  state's too.
- The oracle is TLC 1.8.0 at 5073dc5, the build of the v1.8.0 release
  now: `TLCGet("revision")` is its. TLC there gives a function it keeps
  lazy, updated by `EXCEPT`, the value the update gives in an initial
  predicate, an action, `ENABLED` and a temporal property, as Manyan
  does (tlaplus#1515), and SANY's tests gain its `Github1515` models.
- `Print` and `PrintT` in a fairness condition or a temporal property
  print as TLC prints them: as the search expands each state, Manyan
  evaluates there what TLC does, each order of solution's conditions on
  each step and on the state, then each tableau node's literals on each
  successor, in the order TLC's table holds the successors, and the
  actions they take print with them, as `ENABLED <<A>>_v` and
  `WF_v(A)`'s steps do. The check after the search prints nothing again
  but where TLC evaluates the properties again, naming those a
  counterexample violates.
- Where TLC's graph of a temporal property meets a state it has expanded
  anew, it tests the tableau's literals there and generates the state's
  successors again, so what they evaluate prints again. TLC builds a
  graph for each order of solution with a tableau, in turn as it expands
  each state, and so does the search now, for each of them, not the
  first property's alone: the actions, the model's constraints and the
  conditions print again where TLC's do, action by action, and the
  search stops where one of the graphs meets a finite counterexample, as
  TLC does, the properties after it printing nothing more.
- A temporal property's constant parts are evaluated once, as TLC
  translates the property as it starts, and again only where it names
  the properties a counterexample violates: SANY's test model
  Github1515DoubleEval prints "ARG-EVALUATED" once, as TLC does.
- The constant definitions an instance brings, `I!D` for `I == INSTANCE
  M` or `D` for an unnamed one, are evaluated as TLC starts, in the order
  the module's context has them, and kept, once for each instance: their
  `Print`s show then, not where they are used. A constant function
  definition, `f[x \in S] == e`, is computed as TLC starts too, whether
  or not anything has used it yet.
- The port of SANY's tests finds a module in a file named in another
  case, as SANY does on the file systems they are written on, and reads
  an `EXTENDS` list to its last name, not into the lines after it.
- A set whose elements do not compare, as `{1, "a"}` or `{1..1, Nat}`,
  fails where TLC sorts it, not where it is made: `x \in S` compares
  each element in turn for equality, so `1 \in {1, "a"}` is TRUE, as is
  `Cardinality({} \X {1..1, Nat}) = 0`, while counting, enumerating,
  comparing, printing or fingerprinting it fails with TLC's error. `x \in
  {e1, ..., en}` written in place compares x with each element in the
  order written, as TLC does, and `UNION` of sets combines them as TLC
  does, not sorting the set of them; printing a value first sorts the
  sets a product, `SUBSET` or `UNION` keeps, and an initial state that
  cannot be printed fails as TLC's unexpected exception.
- `-lint` checks the levels of proofs and of ASSUME/PROVE, as SANY: the
  expressions of each step and fact, a non-constant `TAKE`, `WITNESS`,
  `HAVE` or `CASE` for a temporal goal, a non-constant bound of a
  temporal `PICK`, and a temporal bound of a `NEW`. `NEW STATE`, `NEW
  ACTION` and `NEW TEMPORAL` declare constants of their levels.
- A module named in `EXTENDS`, or in an `INSTANCE` before a submodule of
  its name, is the module of its file, as SANY reads it, not the
  submodule; a submodule named as a module read so is an error, two
  modules of that name, as SANY reports it.
- A QED step's name is a fact in its own proof, and has no operands, as
  SANY: `<1>a QED BY <1>a, <1>b` reports the unknown `<1>b`. The
  arguments of a subexpression's selectors are resolved as the path
  reaches them, so `<1>a!<<!>>!(x)` reports the operand `<<` first.
- Functions and records of as many arguments order as TLC's, by their
  domains first, then their values: `{[a |-> 2, b |-> 1], [a |-> 1, c
  |-> 1]}` is in that order, as a set of messages of different fields is
  printed, and as `CHOOSE` takes the least.
- Sets print as TLC prints them: `SUBSET S` of S of 7 elements or more,
  and `[S -> T]`, `[a: S]` and `S \X T` of 2000 or more, as written,
  where TLC's pretty printer breaks `SUBSET {...}` over lines and reads
  `Nat` as a name. The states of a trace and of a temporal property's
  counterexample hold the sets they were made with, rebuilt each from the
  one before as TLC's, not those of the stored states. `Print`,
  `PrintT` and `ToString` count the parts of such a set of an infinite
  part, failing as TLC: `PrintT([Nat -> {}])`; `Assert` prints it as
  written.
- TLC's errors on sets it keeps as written: comparing one with another
  kind of value names its elements; `S \X T` tests membership part by
  part, a value not a tuple failing as TLC's, and is a
  `SetOfTuplesValue` in a casting error; a set of functions names a value
  that is not one unbroken, and fails on a function over `Nat`; a filter
  of a set TLC keeps as written whose predicate is not a Boolean fails
  with TLC's own message testing membership or enumerating. Applying a
  function over an interval to a non-integer, or one over a small domain
  of another kind, fails as TLC.

2026-12-05 0.21.0:

- `Trace` is TLC's where no state is complete yet: `<<[]>>` in an
  assumption of a spec without variables; with variables, and in Init
  before each is set, it fails naming the first unset; and where Init is
  evaluated again to print a behavior, it is the state being built, not
  `<<>>`.
- `S \cup T` fails as "not both enumerable" only where S or T is a set
  TLC cannot enumerate at all, as `Nat`, `STRING` or `Seq(S)`; one it
  can, as `[STRING -> {1}]`, it enumerates, and fails as that set does,
  as TLC (model-checker-hardening manyan-020's last case, #437).
- With workers, `TLCSet("exit", TRUE)` in an initial predicate of 256
  states or more stops the search before it expands any, as with one
  worker and TLC, where the workers expanded the first level.
- A temporal property's counterexample orders a state's successors as
  TLC's table of them does where a step goes to the state itself: TLC
  puts the state in again for the stuttering step, and a full table
  grows there, where Manyan left it as it was and so took another cycle.
- A simulation checks a temporal property on each behavior with the
  values of its conditions on that behavior, where it took those of the
  behavior before when the two had as many states and steps, and so
  missed a violation or reported one that was not.
- With workers, an invariant violated in a level they expand, past 4096
  states, with a temporal property, no longer hangs: the search checked
  the properties before it with the workers, which were still at the
  level, and then waited on them for ever.
- A simulation evaluates the conditions of a temporal property, and of
  fairness, on each behavior's states and steps, as TLC does as it adds
  them, where it evaluated only those the check came to: an error in
  one, as `SF_Head(<<>>)(A)`, stops it as TLC's does.
- A simulation whose initial predicate overflows TLC's Java stack prints
  no counts, as TLC's simulator, which the error leaves at once.
- A temporal property printing as it is checked no longer frees
  uninitialized memory: the successors generated again, kept only with
  symmetry or a view, were taken as zeroed past the states.
- `-dump dot` with an ALIAS that fails no longer leaks the state's label.
- `JsonSerialize` of a file it cannot open no longer leaks its text.
- `-sym` of a spec with no generic calls no longer sorts a null array.
- With workers, they evaluate the conditions of the properties and
  fairness after the search, where one process did, and the check after
  takes each value evaluated there, where under `\A x \in S` it
  evaluated it again: Examples' AllocatorImplementation takes 0.94s with
  four workers, from 1.96s, and 2.4s with one, from 3.0s.
- With workers, they compute TLC's fingerprints of the states, and from
  them the order of each state's successors in the check of a property,
  where one process did, and did again for each node of the state, past
  65536 states: the liveness bench at N = 7 with one property takes 6.8s
  with four workers, from 7.4s, and at N = 6 with both 1.75s, from 1.91s.
- `ENABLED <<A>>_v`, as of each `WF_v(A)` and `SF_v(A)`, makes its
  condition that v changes once, where it made it at each evaluation:
  Examples' AllocatorImplementation, of 122 a state, takes 5% fewer
  cycles, 2.46s with one worker, from 2.58s, and 0.72s with four, from
  0.76s.
- A temporal formula keeps `[]A /\ []A` and `<>A \/ <>A` as TLC does,
  where Manyan made them `[]A` and `<>A`: `<>([]TRUE /\ []TRUE)`, the
  negation of `[]TRUE ~> FALSE`, is checked with TLC's tableau, not as
  `<>[]TRUE`, and the counterexample is TLC's.
- With one worker the liveness check keeps the states it decodes within
  their 32 MB, as with more, where the conditions' evaluation after the
  search kept them all, and building the product no longer takes memory
  for each state: an 823K-state `[]<>P` under fairness checks with
  `-metadir` under a 200 MB limit, where it needed 250 MB.
- With `-metadir`, the liveness check keeps its product with the tableau
  in files, as the states: its nodes, their successors, each state's
  nodes, and the values of its conditions; each node's search fields,
  which each worker writes, apart and in memory. The 823K-state check
  runs under a 90 MB limit with one worker, where it needed 200 MB, and
  225 MB with four, where it needed 300 MB: the search of its components
  queues each node once, and the decoded states take at most a sixteenth
  of the memory, shared by the workers, where they took 32 MB each.
- The memory `-fpmem` takes its share of, and the decoded states their
  sixteenth, is the least limit of the cgroups the process is in, from
  its own up, where it was the limit of the root one, which a container
  sets but a systemd unit's `MemoryMax` or a nested cgroup does not. The
  823K-state check runs under 75 MB with one worker and 125 MB with
  four.
- With `-metadir`, the liveness check keeps its arrays of an element for
  each state, the TLC fingerprints, where each state's steps start, and
  the sizes of TLC's tables of successors, in sparse files of the run.
  With one worker, so are the nodes' search fields and the search's
  stacks. The 823K-state check runs under 45 MB with one worker, as
  fast as without a limit, and under 30 MB at the disk's speed; under
  110 MB with four.
- The decoded states are kept by a hash table of as many as the budget
  holds, where a table had an entry for each state: 8 bytes a state
  less, with or without `-metadir`. With one worker, the 823K-state
  check under 40 MB takes 22 s, where it took 30 s.

2026-12-03 0.20.5:

- Manyan builds and checks natively on Windows with MinGW-w64, without
  Cygwin, and so do the Rust crates for `x86_64-pc-windows-gnu`. There a
  check has one worker, and `CSVRead`'s delimiter has no groups,
  alternatives or counts (docs/manual.md).
- A fairness subscript may be a call, `WF_Id(x)(A)`, as SANY parses it,
  where Manyan failed the parse.
- `-workers`, `-depth`, `-seed`, `-aril` and `-fpbits` refuse what is not
  an integer, as TLC, where Manyan read it as 0 and checked the model.
- The conditions of the properties and fairness are evaluated on every
  state and step after the search, as TLC evaluates them as it expands
  each state: an error there, as a failing `WF_v(A)` subscript with `A`
  never enabled, is TLC's error where Manyan passed or reported a
  violation.
- `-suppressMessages CODES`, as TLC's: the warnings of these TLC or SANY
  codes are not printed; `ManyanOptions` gains `suppress_messages`, after
  `messages_as_errors`. Each binding follows.
- `[D -> {}]` is empty for a `D` that is not, decided as TLC decides it
  without enumerating `D`: `[Nat -> {}]`, `[STRING -> {}]` and
  `[Seq(S) -> {}]` compare, count and enumerate where Manyan failed
  (manyan-020).
- `[A]_v` of a property, as in `<>[][A]_v`, evaluates `A` first and `v`
  only where `A` is false, as TLC; Manyan evaluated `v` first, and failed
  where it fails though `A` decides (manyan-021).
- A property's tableau is built as TLC builds it, its conjunctions halved
  and `FALSE` kept: `([]FALSE) => Q` evaluates `Q` on the initial states,
  and an error there is TLC's error, where Manyan passed.
- The fuzzers draw what tlaplus/model-checker-hardening and users found
  and they did not: `make fuzz-live` invariants beside properties,
  formulas through operator parameters, primes of functions kept in
  tuples and records, `[]P ~> Q`, and expressions that fail (on 0.20.2
  it finds manyan-015 through manyan-018); `make fuzz-oracle` errors
  kept in the next state's value (manyan-019), and `[D -> {}]` with `D`
  infinite (manyan-020); `make fuzz-live` actions that hold on each step
  (manyan-021); `make fuzz-check` each option TLC's `-help` lists, also
  given `""` and `x` (#42, #45); `make fuzz-lint-oracle` subscripts that
  are calls.

2026-12-03 0.20.4:

A spec reaches the host only with -allow-io; liveness takes less memory;
fixes for #43 and #46.

- IOExec, IOEnvExec, IOEnv, and the IOUtils, Json and CSV operators that
  read or write a file run only with `-allow-io` (`ManyanOptions.allow_io`),
  so checking a spec one did not write, even a single .tla carrying its
  own IOUtils, cannot run a program or touch the host's files (#11).
  `-dumpTrace` writes its file without it. TLC with CommunityModules on
  its class path always lets them; pass `-allow-io` to do as it does.
- A LET definition or operator argument that read the state is evaluated
  once while the state holds: a recursive operator past its 64th call
  (#43) and a liveness counterexample through nested LETs (#46) no longer
  take exponential time and memory.
- Liveness drops its decoded states past 32 MB, grows a state's list of
  product nodes from one, and keeps the successors it generates again
  only under symmetry or a view: an 823K-state `[]<>P` under fairness
  525 → 343 MB.
- With workers, a lone error model's `<>[]` conditions on a large product
  are evaluated in parallel (the same check 3.22 → 2.75 s with 4 workers).

2026-12-02 0.20.3:

Fixes from tlaplus/model-checker-hardening (manyan-015 through manyan-019),
formatter padding, and empty -metadir.

- An operator application that ignores an operator argument has constant
  level even when given a state-level operator or LAMBDA, and a LET in a
  temporal property unwraps before level bounding, as SANY and TLC
  (tlaplus/model-checker-hardening#428)
- Temporal property evaluation during search mirrors TLC's OrderOfSolution
  (short-circuiting checkAction and checkState) so a failing predicate in
  WF or a folded box does not mask an invariant violation
  (tlaplus/model-checker-hardening#429)
- Tableau consistency checks literals in formula order so `[]P ~> Q` and
  `[]P => Q` do not evaluate `Q` when `[]P` never holds, while checking
  all tableau nodes across states as TLC does
  (tlaplus/model-checker-hardening#430)
- Lazy functions and filters created under a prime or `\cdot` keep the
  shifted state and level, fixing primed selections such as
  `<<[t \in {1} |-> x]>>[1]` (tlaplus/model-checker-hardening#431)
- A standard-module error inside a function constructor in Next exits 75
  as TLC's FingerprintException rather than 255
  (tlaplus/model-checker-hardening#432)
- `-fmt` sizes its padding chunk from its string literal (#44) and
  `-metadir ""` is rejected before walking parent directories (#45)

2026-12-01 0.20.2:

Passes tlaplus/ValidationTestSuite in TLC's place, and -symbolic's
fixes from its Apalache models.

- `-metadir` makes the directories it names that do not exist, as TLC
  does, where it failed with `cannot make`: tlaplus/ValidationTestSuite
  gives each run a directory under a `/tmp` its sandbox leaves empty

- A value with a string holding `"` prints on one line, as TLC's pretty
  printer, which cannot parse it, prints it (ToJson's output)
- `ToString` and `ToJson` print a record before the search, and a
  variable's in its state's invariants, as TLC 1.8.0 at 40a7882 does: the
  roadmap's and manual's difference no longer holds

- `-symbolic` checks a specification extending Bags with a variable or
  constant named as a `LET` definition of Bags', where it refused it
- `-symbolic` replays a `CHOOSE` no element satisfies with the element
  it chose, as Apalache's is then some element, where it reported a bug
- `-symbolic` refuses `STRING`, and an `UNCHANGED` of a variable already
  assigned, as Apalache does
- `-symbolic` checks `BagOfAll`, where it said it did not support it
- `-symbolic` reports the action invariant of a step before the state
  invariant of the state it reaches, as Apalache checks them; and
  `tests/symbolic_runner.py` names Apalache's violated invariant by its
  number among those of its level, where it counted all of them
- `tests/spec/validation` and `tests/symbolic/validation`, ported from
  tlaplus/ValidationTestSuite by `tests/validation_port.py`: the models
  that reach code the other tests do not, and one for each feature

2026-11-29 0.20.1:

TLC's -messagesAsErrors and -DTLA-Library, and properties through
operator arguments, as TLC expands them.

- `-messagesAsErrors CODES`, as TLC's (#42): the warnings of these TLC
  and SANY codes are errors, as TLC reports them; `ManyanOptions`
  gains `messages_as_errors`, after `gzip`
- `-DTLA-Library=DIRS`, as TLC's (#40): a module not beside the spec is
  looked for in each directory, in order, before the standard modules
- fixed (#41): a PROPERTY through a call of an operator parameter, an
  operator or a LAMBDA given as an argument, is expanded as TLC expands
  it, where Manyan said it could not handle the temporal formula

2026-11-29 0.20.0:

The oracle is TLC 1.8.0 at 40a7882, and `@` is what TLA⁺ says it is.

- the oracle is TLC 1.8.0 at 40a7882, every test blessed by it;
  `TLCGet("revision")` names that build
- fixed: in `[f EXCEPT ![d] = e]`, `@'` is `(f[d])'`, where it was `@`, in
  model checking, simulation and `-symbolic`; TLC still takes `@`
  (tlaplus#1521): a semantics test, as Apalache's verdict
- `-lint`, as SANY 40a7882: `@` is of the level of the function its
  clause updates, so `@'` of an action is a level error; `{<<@>> \in S}`
  is a set, not a filter; `@` as a declared or bound name, a label or a
  field was already a parse error. Upstream's 46 cases of `@` pass
- `ToString` and `ToJson` print a record as TLC's Java keeps it, as
  written, in the search; `CounterExample` as TLC builds it, its state
  first
- fixed: `s!Q(Small)`, `s` a variable, is refused as SANY refuses it,
  before its arguments are resolved
- tests of TLC's open bugs: an `EXCEPT` on a lazy function TLC ignores
  (tlaplus#1515), which Manyan applies; a liveness violation TLC missed
  (tlaplus#1523), which both report

2026-11-29 0.19.1:

- 0.19.0 on npm: its release skipped the WebAssembly package, as a test
  of it still expected a simulation without an error to report no states
  generated. The checker is 0.19.0's.

2026-11-29 0.19.0:

TLC's files and the options that keep them: Manyan writes, reads and
names its run's files as TLC's do, and keeps the states found there.

- `-dump FILE` (the states, as a trace prints them) and `-dump dot FILE`
  as TLC writes them: in its order, with stuttering steps, `-view` and
  `-difftrace` labels, the `ALIAS`, a failed state's steps, and the graph
  closed when there is no initial state
- `-dumpTrace tla FILE`, beside `json`; each format once, in the order
  given, after the `-postCondition`s, as TLC; it loads Integers, as TLC's
- `-metadir DIR`: the run's directory, named as TLC names it. The states
  found, their records and the steps liveness checks are mapped from
  files there, and the fingerprint set keeps its latest states in
  memory and the older ones in a sorted file, as TLC's `DiskFPSet`;
  `-fpmem` (ignored before) sets its share of the memory, of a Linux
  container's limit too. In a container without swap, PaxosCommit (1.32M
  states, 149 MB in memory) checks under 50 MB in 180 s and under 30 MB
  in 984 s, and is killed under 100 MB without `-metadir`. A temporal
  property's check stays in memory ([roadmap](docs/roadmap.md))
- `-checkpoint N`, `-recover DIR` and `-gzip`: a check goes on from a
  checkpoint, temporal properties' steps too, with any number of workers
- `ManyanOptions` gains `dump_text`, `dump_traces`, `metadir`, `fpmem`,
  `checkpoint`, `recover` and `gzip`, which move the fields after them;
  the Python binding follows. `postconditions` (`-postCondition`) are
  checked before the configuration's, as TLC's
- simulation: TLC's closing report (its progress line with the behaviors'
  lengths, the states generated and the seed) where TLC prints it;
  postconditions after an error and an unassigned successor; an
  instance's initial predicate named as TLC names it
- fixed: `-view` prints a VIEW's tuple as TLC; an instance's `LAMBDA`
  substituted for an action; `-fmt` keeps the arguments of an operator
  written as a name; `TLCGet("spec")`'s fields; concurrent runs in one
  `-metadir` or `states` no longer collide on the run's directory
- fuzzing: `fuzz-check` draws `-noGenerateSpecTE`, `-metadir` and
  `-gzip`; the runners keep a simulation's closing lines, but for their
  numbers, which after an error are TLC's worker's race
- the Python package checks TLA+ only: its temporal compiler moved to
  soasme/temporal-typing

2026-11-26 0.18.0:

A hardening release: the fixes for what a red-team pass and
tlaplus/model-checker-hardening found, and a fuzz harness that reaches
where those bugs were. Manyan at this release agrees with TLC on all 2000
entries of a model-checker-hardening pbt campaign.

- fixed, memory safety: buffer overflows, NULL dereferences, undefined
  behaviour and `-stack` bypasses in the core and `manyan-std.c`
- fixed, values: `EXCEPT` and `@` scoping, lazy empty sets and functions
  (`SYMMETRY`, set unions, comparisons), a record compared with a tuple or
  function in a set union fails as TLC's does
- fixed, liveness: `TRUE`, `FALSE`, `BOOLEAN` and `STRING` as action and
  fairness subscripts; `[]WF_v(A)`; `LET` in temporal formulas; `INSTANCE`d
  properties; temporal constants folded without hiding TLC's tautology
  and trivially-false checks; an error formatting cascade that took
  exponential time
- fixed, configuration: an invariant or property `LET ... IN e` whose
  definitions use a variable is checked on the states, as TLC bounds a
  `LET`'s level; a property part that is `FALSE` makes the spec trivially
  false, as TLC's
- fixed, simulation: a temporal counterexample prints the behavior kept,
  without what Init and Next print again
- fixed: parser, resolver, lexer and formatter edge cases; symbolic
  checker and typechecker bugs (#14, #15, #21, #26-#31, #39)
- fuzzing: `fuzz.py diff` draws lazy and mixed values, `EXCEPT` out of
  the domain, `AssertError` and small CONSTANT/SYMMETRY/TLCSet models; `live`
  draws `~`, `LET`, constants, keyword subscripts, nested fairness and `~>`
  and `INSTANCE`; new `make fuzz-typecheck`, `fuzz-sym` (`-symbolic` against
  the explicit search), `fuzz-fmt-oracle` and `fuzz-lint-oracle` (against
  SANY); `make sanitize` and `test-again` cover symbolic and typecheck;
  `tests/tla/Tableau.tla` models the temporal simplification

2026-11-24 0.17.0:

- `-lint` (`ManyanOptions.lint`): runs SANY's parsing, module resolution,
  semantic analysis, level checking, warnings and record-field lint without
  a `.cfg` file or model checking (exits 0 on success, 150 on error; 72
  tests verified against SANY and all 433 tlaplus/Examples modules,
  ~3.7 ms median)
- `-fmt` (`ManyanOptions.fmt`): formats a TLA⁺ module to standard output in
  one canonical 80-column layout without needing a `.cfg` file or imported
  modules, preserving preamble/postscript text, all `\*` and `(* ... *)`
  comments (including PlusCal and `@type` annotations), nested modules and
  TLAPS proofs (idempotent and SANY-valid across `tests/fmt` and all 433
  tlaplus/Examples modules, ~3.1 ms median)
- SANY semantic & level checking: full modular higher-order and `INSTANCE`
  level constraint checking, `LOCAL` placement, `RECURSIVE` definition
  sections and arity/primed-parameter rules, label scoping and parameter
  rules, `EXTENDS` symbol unification, `INSTANCE WITH` checks, function
  application arity, `@` outside `EXCEPT`, and built-in redefinition checks
- TLA⁺ models & fuzzing: added `tests/tla/LevelCheck.tla` (32,000 states)
  and `tests/tla/Fmt.tla` (3,926 states), both checked against TLC; added
  `make fuzz-lint` and `make fuzz-fmt` under sanitizers
- fixed: `(ENABLED A)'` evaluated `ENABLED A` in the current state instead
  of the next state in both explicit and `-symbolic` checking (#10); moving
  the next state into the current state on `'` also fixes nested `ENABLED`
  isolation, stateful thunk caching across `'`, `ENABLED` of action
  parameters in temporal formulas, and `-symbolic` refinement of partial
  next states and fair actions guarded by `(ENABLED A)'`

2026-11-23 0.16.1:

- Python: `manyan.check(spec, **options)` checks in Python's own process,
  through the library the wheel carries, its options `ManyanOptions`'
  by name; it gives what `manyan.run` gives. Not on Windows, whose wheel
  has no library
- Linux: a wheel for glibc (manylinux_2_17) and one for musl
  (musllinux_1_2, was 1_1), each with its library
- C API: `manyan_check` may be called again; each check is as the first
  in a process, and frees what the last made as it starts, so a result's
  values live until the next check, not until the process ends. An error,
  a parse error among them, returns its exit status where it exited
- `make lib` builds `libmanyan.so` (`.dylib` on macOS); `make test-again`
  checks every test twice in one process
- fixed: two copies from a null pointer of 0 bytes, which UBSan on Linux
  reports

2026-11-20 0.16.0:

- the oracle is TLC 1.8.0 at bc1b506, every test blessed by it
- `TLCGet` and `TLCSet` take every key TLC 1.8.0's do: named registers
  (`TLCSet("s:k", v)`, `TLCGet("s:k")`, read by `TLCGetOrDefault` too),
  `"all"` and `"all:named"`, `"spec"`, and `"stats"` of a search;
  `TLCGet("generated")` is defined during a search, as TLC counts it.
  TLC's own test-model/TLCSet.tla is a test
- an action of no definition is named `UnnamedAction` in
  `TLCGet("action")` and in the result's `actions`, where it was
  `Action`, as TLC names it; a trace still prints `<Action line ...>`
- fixed: an initial predicate seen through an instance that substitutes
  another variable for one of its own is unnamed, as TLC's: a simulation
  prints `<Initial predicate>`; two `[][Next]_v` conjuncts are an error
  after both subscripts are warned of, as TLC orders them
- states in less memory: a variable's value many states share is stored
  once, its parts when the whole does not pay; a state's record 32 -> 20
  bytes, a fingerprint's slot 8 -> 4; the store mapped with one worker as
  with several. Bench, peak MB: counters 68 -> 50, closure 13 -> 8,
  queue 16 -> 10; ElevatorSafetyLarge 65.6 -> 26.1 bytes a state
- liveness in less memory: each property's product dropped with it,
  steps and product nodes mapped, a value many states share decoded
  once; aba_asyn_byz 5.07 -> 3.98 GB, CoffeeCan3000Beans 5.54 -> 4.67
  GB. A filter over a record set or a product makes each element in
  turn: CoffeeCan at 1500 beans, safety 495 -> 160 MB
- full bench: four of the six models that held more than 4 GB print what
  TLC prints, ElevatorSafetyLarge's 59 million states among them; 177 of
  197 print what TLC prints. TLC does not finish the other two
- faster: the bench's liveness 0.18 -> 0.14 s, interning looked up by a
  value's fingerprint hash; `-symbolic` proves sums equal by their terms,
  compares `x \in lo..hi` with its bounds, restarts as Glucose and
  minimizes learned clauses as MiniSat: Paxos at length 7 81 -> 38 s,
  tests/symbolic's slowest 22 -> 0.7 s
- `make test` 96 -> 37 s; `make test-tla` 171 -> 129 s

2026-11-19 0.15.1:

- fixed: npm's `run()` and `npx manyan-wasm` threw "Unexpected end of
  JSON input" for `-version` or a usage error, where no check begins; the
  result is null there, as Python's `manyan.run` gives None

2026-11-19 0.15.0:

- full bench: every exhaustive-search model of tlaplus/Examples, each run
  capped at an hour (`make full-bench MAX_RUNTIME=all TIMEOUT=3600`): 173
  of 197 print what TLC prints, 27.6x as fast. A guarded run counts the
  pages macOS swapped or compressed toward its memory cap, and is killed
  with under 4 GB of disk left
- WebAssembly: a browser's stack holds a recursion deeper, 1,647 levels of
  one through arithmetic where 939 were: Binaryen inlines nothing into the
  evaluator, and arithmetic is computed in the call's frame
- fixed: a recursion of constant operators that kept more calls than the
  table had room for when it began, as one over about a thousand deep,
  hung; the table grows as a call is kept too
- `ManyanOptions.result`: what a check found, as values `manyan.h` reads:
  the first counterexample's states, actions and loop, what it violates,
  and the counts reported. `make test` checks it against the printed
  report on every test (tests/result.c)
- `-result FILE` writes that result in JSON, its values as Apalache's ITF
  writes them; Python's `manyan.run(args)` gives it as Python values
  (python/README.md)
- npm: `run()` resolves to `result` too, the result as JavaScript
  values (javascript/README.md); the playground shows a counterexample
  state by state, the variables each step changes marked, and a step's
  location selects its action in the module
- the site at soasme.github.io/manyan: docs/ as HTML pages, a home page
  (docs/index.md), and the playground at playground.html (`make site`)

2026-11-16 0.14.0:

- `pip install manyan`: wheels of the executable a release ships, for
  macOS, Linux and Windows, installed onto the PATH; `python -m manyan`
  runs it too
- `npm install @soasme/manyan`: Manyan compiled to WebAssembly, run on files in
  memory in a Worker, in a browser or Node.js; one worker, which prints
  what any number print. tests/spec gives the executable's output with it
  but for the tests that run a process (`make test-javascript`)
- a playground at soasme.github.io/manyan, built from main on each push
- where `long` is 32 bits, as in WebAssembly: an `ALIAS`'s `_format`
  index past an int is TLC's `IllegalFormatArgumentIndexException`, and
  the count of states generated passes 2^31

2026-11-16 0.13.0:

- etcd's raft trace validation gives TLC's output. CommunityModules'
  `FoldSeq`, `SelectInSeq`, `SelectInSubSeq`, `SelectLastInSeq`,
  `SelectLastInSubSeq`, `IsPrefix`, `FoldBag`, `FoldFunction` and
  `FoldFunctionOnSet` are computed in C, as TLC's Java; `manyan_apply`
  applies an operator argument in the C API. `TLCGet`'s counts in a
  temporal property's atoms are TLC's once it has expanded the state, and
  a finite counterexample found before a deadlocked state is reported in
  its place. Under `VIEW` or symmetry, the steps regenerated for a
  property's actions neither print nor stay in memory. An operator prints
  as `<Operator Name>`
- `Print` in the actions prints again where TLC generates a state's
  successors again: as its tableau checker meets the state anew in a
  temporal property's product, which the search now builds as it goes
  once the actions have printed, and as it rebuilds a counterexample
  from `Init`. A counterexample TLC finds while it expands a state stops
  the search there, as TLC. All 28 traces etcd's interaction tests log
  give TLC's output; `make etcd-bench` logs and checks them
- A definition a configuration puts in place of a name is computed again
  at each use of the name, as TLC, where it prints or draws; at startup,
  again for each module extending the name's. A constant definition of
  the root module is computed once inside an instance too: etcd's
  probe_and_replicate trace takes 3.5 s, from 44.5 s
- TLC's fingerprints, with its polynomial `-fp N` (the first by default,
  where TLC picks one at random): a temporal property's counterexample
  follows TLC's order of a state's successors, model checking draws as
  TLC does, and `TLCFP` gives TLC's value (`fp` in `ManyanOptions`).
  With the same `-fp`, all 900 random graphs of `tests/fuzz.py live`
  print TLC's counterexample, from 897
- Less memory a state: its steps are kept apart, and only for a temporal
  property, and a slot of the fingerprint set holds half the fingerprint,
  the state's record the rest. With one worker the records are mapped
  once and each fingerprint table on its own, unmapped when it grows,
  where malloc kept the blocks it freed. With more, workers put a new
  state's encoding in the store and write 8 bytes a successor, from 24.
  MCKVSSafetySmall holds 511 MB with one worker, from 798, and the search
  753 MB with four, from 1197
- A constant operator whose body loops, over a set or by recursion, is
  computed once for each list of arguments of one value each (Booleans,
  integers, strings, model values), where TLC computes it at each call:
  again where it prints, draws or reads the run, and with an argument
  that prints or fails evaluated as TLC does. A native of `manyan.h` that
  is not a function of its arguments calls `manyan_effect`. Huang's
  `DyadicRationals`, whose GCD is quadratic, checks in 9.5 s, from 36 s
  (TLC 34.6 s)
- `TLCEval` converts its value as TLC does: an interval to its elements,
  a tuple, record or `[x \in S |-> e]` to a function of its pairs, which
  fails as a function when applied outside its domain
- TLC's command lines: `-inv EXPR` and `-invlevel N` add an invariant,
  `-postCondition M!Op` a postcondition, and `-dumpTrace json FILE`
  writes the counterexample in TLC's JSON, as TLC's `_JsonTrace` does;
  `-noGenerateSpecTE`, `-teSpecOutDir`, `-lncheck` and `-h` are taken, so
  etcd's trace validation script runs. In the C API, `invariants`,
  `postconditions`, `dump_trace` and `no_te_spec` of `ManyanOptions`
- `DOMAIN` of a state of `Trace` is its variables' names, not an interval
  of numbers; a postcondition's records keep their order as written for
  `JsonSerialize` after a temporal property's counterexample too
- liveness with workers: the groups of a property's error models, one
  tableau each, are checked by the workers, then in order by the search
  where one is violated or a worker could not tell; a level of fewer
  batches than workers forks no more workers than it has batches. The
  quick bench's liveness 43% faster with 8 workers, SimpleAllocator 79%,
  MCAlternatingBit 73%, DijkstraMutex 37%
- An operator `F(a, b)` the configuration substitutes by a constant `C`
  without parameters (`F <- C`) applies `C`'s value to its arguments, as
  TLC: an operator table `C(2, 0) = 1` was taken whole, so a violated
  invariant could pass
- Under a `VIEW` or `SYMMETRY`, a fairness condition's action is evaluated
  on the steps to the successors themselves: it was evaluated on the step
  to the state kept for the successor's fingerprint, so a fair cycle could
  be missed and a violated property pass
- A filter `{x \in U : P}` of a `UNION` TLC keeps tests the elements of
  its sets in turn, duplicates too, as TLC: it tested them sorted, so the
  states counted, the counterexample and an error of `P` could differ
- Under a `VIEW` or `SYMMETRY`, workers keep the state one process keeps
  for a fingerprint, the first found: they kept the one a worker claimed
  first, so the trace, the invariant checked and the verdict could differ
  from one process's

2026-11-14 0.12.0:

- faster evaluation: Naturals' `<`, `\leq`, `>`, `\geq`, `+`, `-` and `*`
  of two integers are computed where they are called, and `x[k]` of a
  variable reads the state directly. refinement 7%, recursion 7%,
  counters 5% faster with one worker
- liveness with workers: the error models of a property are searched by
  the workers, then in order by the search where one is accepted or a
  worker could not tell. AllocatorImplementation twice as fast with 4
  workers
- liveness with workers: the workers evaluate the conditions a property's
  error models take on every edge, and those of the offers of the
  product's components, before the search takes them. ReadersWriters
  and MCLiveWriteThroughCache twice as fast with 4 workers,
  AllocatorImplementation 10% and TestGraphs 25% faster

2026-11-14 0.11.0:

- experimental: `-typecheck` checks a module's types as Apalache's
  `apalache-mc typecheck` (Snowcat) does: `@type` and `@typeAlias`
  annotations, inference with records, variants and rows, Apalache's
  messages and exit statuses. All 75 of Apalache 0.63.0's type checking
  tests give its outcome (tests/typecheck/apalache, ported by
  tests/apalache_port.py), and of all 62 annotated modules of
  tlaplus/Examples
- `-symbolic` makes Apalache's `Gen(n)` from the types `-typecheck` infers:
  Bug2973 and Bug3158 of Apalache's tests now run, and 182 of them give its
  outcome
- `-symbolic` refuses what Apalache refuses: a type error, a recursive
  operator or function, a set or `<<>>` of an open type, a `Repeat` of no
  literal count, a constant configured with a value not of its type, a
  set of sets of functions it would expand, a `LET` definition of an
  extended module named as a variable of the root, a disjunct that assigns
  other variables than its siblings; 33 more of Apalache's tests,
  those it refuses, give its outcome
- `-symbolic -max-error N` finds up to N violations told apart by the
  configuration's `VIEW`, as Apalache's `--max-error` with `--view`; its
  View, View2 and Test1305 tests give its count of errors
- `-symbolic` checks temporal properties under the specification's weak
  and strong fairness, as TLC does: a counterexample is a fair lasso, or
  one stuttering forever at its last state
- `-symbolic` checks `CONSTRAINT` and `ACTION_CONSTRAINT` as TLC does:
  a state outside them has its invariants checked but is not expanded
- `-symbolic` checks `ENABLED` in an invariant, a property or an action
  as TLC does; with a property under fairness, or constraints, a deadlock is TLC's, a state
  without a successor in any behavior, and a property is reported only
  once no invariant is violated and no state deadlocks
- `-symbolic` exits with TLC's 11 for a deadlock, and prints an invariant
  an initial state violates as TLC does
- `-symbolic` makes `Gen` of strings, uninterpreted types and variants,
  as Apalache does: a string the specification has or a fresh one
- `-symbolic` makes `Gen` in an operator whose parameters leave its type
  open, of the type each call instantiates
- a counterexample prints a state once where it moves only between the
  property's tableau nodes, as TLC does; it printed the state again, as
  an `<Initial predicate>` or a step to itself
- `tests/fuzz.py live` (`make fuzz-live`) checks random temporal
  properties of random state graphs under weak and strong fairness
  against TLC, with ten of its fingerprint polynomials, as the lasso TLC
  picks of several follows its fingerprints: of 900, on three seeds, all
  verdicts and 899 counterexamples are TLC's (before nested properties)
- `{x \in SUBSET S : P}` and `{f \in [D -> R] : P}` take each element in
  turn, as TLC does, keeping only those that pass, so `S` may have more
  than 24 elements and `[D -> R]` more than 100 million: Examples' SpanTreeTest5Nodes, a filter
  of the 2^32 sets of edges of five nodes, gives TLC's result (TLC 590 s,
  Manyan 168 s); it failed with an overflow
- a simulated counterexample that stutters at its end steps by no
  action in `CounterExample`, TLC's `UnnamedAction`, as TLC's simulator
  makes it
- a simulation checks the initial states' invariants as the search
  does, in the scratch arena: a record made there is written by `ToJson`
  in the order it was written, as TLC writes it
- an arena's memory is aligned for a 128-bit integer: `-generate`'s
  random order of a set's elements was stored misaligned (found by
  `make fuzz`)
- a simulated behavior's temporal properties are checked as TLC's
  simulator checks them (LiveCheck1): without its finite stuttering, on
  a product that steps on from the nodes new at each position only;
  `(x = 1) ~> (x = 2)` on a behavior that stays at `x = 1` is no
  violation then, as in TLC; with no fairness, its counterexample is
  the one TLC's search of that product (LiveCheck1) prints
- `tests/fuzz.py sim` runs a model that prints or asks one behavior
  only: TLC's worker goes on past an error until it is stopped, and what
  it prints then races
- a generated behavior's `Trace` writes each state's `_action` first in
  `ToJson`, as TLC's record of a state and its action holds it
- a counterexample's cycle ends with the step into its first state, as
  TLC's does; a move between that state's tableau nodes printed it twice,
  the last labelled `<Initial predicate>`
- `tests/fuzz.py live` checks nested temporal properties too; of 900 on
  three seeds, 896 counterexamples are TLC's
- `tests/tla/Tableau.tla` models the tableau: it accepts exactly the
  lassos a formula holds on, for the formulas of depth three over two
  predicates on every lasso of up to three states
- `[][]A` is `[]A` and `<><>A` is `<>A` in a temporal property, as TLC
  simplifies them: the counterexample to `<>[][]P` went around its cycle
  twice
- a temporal property whose negation has more than 64 eventualities
  `<>A` is checked right: their 65th shared the first's mark of being
  deferred, so a fair cycle that fulfils both at different states was
  missed. A tableau node defers `<>A` when it is among its next formulas
- an error evaluating fairness is the one TLC reports first: weak
  fairness's `ENABLED` is evaluated with the actions on each step, before
  strong fairness's on the state
- `UNION S` of an `S` with an element that is not a set fails as TLC's
  does, "some element of s is nonenumerable"
- the counterexample to `<>[][A]_v` takes a step that is not `A`, as
  TLC's does; it could stutter, a behavior that satisfies the property,
  and named no property violated
- the counterexample to a property under strong fairness goes through a
  component TLC's search finds first: TLC checks SF_v(A) as A eventually
  never enabled, then as A taken infinitely often, so it stutters where A
  is disabled when it can; and as TLC, the cycle starts where the search
  entered the component, not at its node nearest an initial state
- a counterexample's cycle is built as TLC builds it: a walk from its first
  state that takes an edge meeting a fairness condition as soon as it sees
  one, then the shortest way back; it went by a shortest path to each
  condition in turn, through some states again and again
- a counterexample under weak fairness whose action is never taken goes
  through a state where it is disabled, as TLC's does; it stuttered at a
  state where it was enabled, a behavior that is not fair
- a temporal property's actions are evaluated once for each edge of the
  state graph: Examples' AllocatorImplementation 1.34 → 0.99 s
- tests/tla/Liveness.tla models the search for a fair cycle: on every
  product graph of three nodes, under weak and strong fairness, it finds
  a component exactly when there is a fair cycle, and the cycle it prints
  is fair
- tests/tla/InitSlices.tla models how workers slice Init: every Init of
  choices three deep gives its states in one process's order, sliced to
  each depth, one slice or two at a time
- an initial state's invariants keep the values of operator arguments, as
  every other state's do: a recursive operator with an accumulator, in an
  invariant of 5552 initial states, 24.5 → 0.6 s
- `-workers N` evaluates a temporal property's actions on the edges in
  parallel before its check: AllocatorImplementation 0.75 → 0.52 s with 4
- `-workers N` computes the initial states in parallel too, merged in
  the order one process finds them: Examples' MCBakery, 655200 initial
  states, 1.33 → 0.73 s with 4 workers
- `-symbolic` folds `ApaFoldSet` over a set not yet known as Apalache
  encodes it, where its definition's recursion did not end: Apalache's
  FoldSetInInit test runs (191 give its verdict)
- `-symbolic` reads Apalache's `OVERRIDE_X` definitions, for a constant or
  operator `X` the configuration gives none, and refuses a cycle they
  make, as Apalache does (its ConfigUnsorted test)
- `-symbolic` keeps an `\E` of more than 64 bindings in `Next` as one
  action, as Apalache does, where it split it into an action for each
  binding as TLC does: Apalache's factorization test, an `\E` over
  `2..1000000` twice, takes 0.02 s where it ran out of memory; Apalache's
  tests run with `--tuning-options` now run too (190 give its verdict)
- the configuration's `_PERIODIC`, evaluated as TLC does at a
  simulation's last progress report, and `_RL_REWARD`, checked and, as TLC
  does without its reinforcement learning, ignored
- the configuration's `_POSSIBLE`, as TLC 1.8.0 checks it: each state
  or action predicate it names must hold in some state or step of the
  model, or the run fails after the search with the counts TLC prints
- TLCExt's `PickSuccessor` asks on standard input whether to take a step,
  as TLC does
- `-symbolic -run-dir DIR` writes each counterexample in Apalache's ITF,
  as Apalache's `--run-dir` does: `violation1.itf.json`, ... and
  `violation.itf.json`, each value by its type
- CommunityModules' `Json` is built in, with its serializers as TLC's
  override writes them: `ToJson`, `ToJsonArray`, `ToJsonObject`,
  `JsonSerialize`, `ndJsonSerialize`
- TLCExt's `Trace`: the behavior to the state evaluated, in a search, a
  simulation, and an `ALIAS` while the error trace is printed
- TLCExt's `TLCEvalDefinition`: the body of the root module's definition
  of that name, as written; `TLCDefer`: TRUE, its expression evaluated
  when a simulation picks the successor it was met for
- TLCExt's `CounterExample` and `ToTrace`: in a postcondition after an
  error, the behavior TLC reports, its steps with their actions, a
  lasso's step back, and the `ALIAS`'s states where TLC gives them
- With `-continue`, an invariant or action property found violated is
  followed by no check of the postconditions, as in TLC
- An assumption of a level above constant is SANY's level error; an
  error raised in one of TLC's evaluation methods (`TLCEvalDefinition`,
  `TLCCache`, ...) is wrapped in its Java method, as TLC wraps it
- With `-continue`, an error evaluating a step is reported as TLC
  reports it: an error in Next is followed by the state's deadlock, or
  reported again as TLC replays it; one in an invariant or action
  property again as an error of the step. A `CounterExample` is
  `[action, state]` and Naturals' Java methods are its own, as TLC sets
  up no trace spec; so is a successor left incomplete, and a finite
  counterexample
- A property `WF_v(A)` or `SF_v(A)` under the specification's fairness
  gives TLC's fair counterexample, not one stuttering where the
  specification's fairness rules it out
- A successor left incomplete is followed by no check of the
  postconditions, as in TLC; manyan crashed on one using `CounterExample`
- With `-difftrace` and an `ALIAS`, the alias's fields that are unchanged
  are left out, as TLC leaves them out, but an error evaluating it
- With `-continue`, an alias failing to print the behavior to a violated
  invariant or action property fails the check and the step, as in TLC
- With `-continue`, a constraint failing on a successor, or a successor
  TLC cannot fingerprint, is reported again as TLC replays the step
- With `-continue`, an error in Init is followed by the initial states'
  violations again, as TLC replays Init; an error in a property's tableau
  on a state stuttering is found where TLC's search finds it
- With `-view` and `-difftrace`, a state after another is printed as what
  changed, as TLC prints it; with `-continue`, an initial state violating
  an invariant shown as the view is followed by no blank line
- With `-continue`, a deadlock followed by a postcondition TLC cannot
  resolve, or by a finite counterexample, is reported as TLC reports it,
  then again as TLC replays the step; an error in Next is reported again
  as first found
- With `-continue`, a check whose behavior fails to rebuild is an error of
  the step, which TLC replays and which may fail again, as TLC reports it
- In a simulation, `Trace` in an `ALIAS` is the behavior to the state
  printed, as in TLC
- `RandomElement` of a set TLC cannot enumerate, or of functions from or
  to one, fails as TLC fails; `-generate` counts the set it draws a
  successor from first, as TLC does
- With `-continue`, a simulation's `CounterExample` past an initial
  state is empty, as TLC's simulator keeps no behavior for it then
- An error checking the temporal properties of a simulated behavior is
  the one TLC meets first, as in model checking: weak fairness's
  `ENABLED` on each step before strong fairness's on the state
- The product graph of a temporal property is built in TLC's order, and
  each node takes its successors in TLC's order: as TLC's table of a
  state's successors holds them, by fingerprint, for a node there when
  its state is expanded; the stuttering step first, then the actions',
  for one added later. Counterexamples TLC could not print, such as a
  lasso stuttering where TLC's walk leaves the root, are gone
- Properties TLC checks without a tableau, such as `[]<>A`, `<>[]P` or
  `WF_v(A)`, are checked as TLC checks them: each disjunct of the
  disjunctive normal form of the fairness and the negated properties is
  an error model, searched in turn on the state graph by the edges that
  keep its `<>[]` conditions, from the initial states and then from the
  targets of the other edges; the counterexample is the one TLC prints.
  So are properties with a tableau: the disjuncts with the same rest
  share one, and their error models are searched in turn on its product
  with the state graph, its promises fulfilled in the cycle
- `make fuzz-sim` also simulates with `-continue`
- `make fuzz-check` checks the models of tests/spec with random options,
  with Manyan (one or four workers) and with TLC

2026-11-12 0.10.0:

- experimental: `-symbolic` checks invariants and deadlock on behaviors of
  up to `-length` steps with a built-in SAT solver, as Apalache's
  `apalache-mc check` does, and replays each counterexample through the
  evaluator; `-cinit` chooses the constants the configuration leaves, as
  Apalache's `--cinit`, under the assumptions; an invariant with primes is
  an action invariant; Apalache's module is built in. 145 of Apalache
  0.63.0's own integration tests give its outcome (tests/symbolic/apalache,
  ported by tests/apalache_port.py), and the 46 models tlaplus/Examples
  checks with Apalache give its outcome, on average (geometric mean)
  hundreds of times as fast (docs/symbolic-bench.md)
- the test runners kill a run past a memory limit and run only as many at
  once as keep to half the machine's memory
- fix: a spec whose named instances grow the string table no longer
  crashes before any output (since 0.9.0; Paxos/MCPaxos, ewd998/EWD998ChanID)

2026-11-11 0.9.0:

- simulation: an alias whose _format Java cannot apply prints the behavior
  once (#1); a conjunct of Next that is no boolean is reported plainly, as
  TLC's TLCRuntimeException; TLCCache keeps a state's value in the state,
  an initial state's for every behavior from it
- no memory is lost once manyan_check returns: make sanitize checks it on
  Linux, and make sanitize-linux runs that in Docker; manyan_alloc gives a
  native memory that lives as values do

2026-11-10 0.8.0:

- renamed to Manyan (github.com/soasme/manyan): the command is manyan, the
  sources manyan.c, manyan.h, manyan-std.c and manyan-std.h, and the C API
  manyan_*, Manyan* and MANYAN_* in place of tpp_*, TPP* and TPP_*

2026-11-10 0.7.0:

- make full-bench checks tlaplus/Examples against TLC (docs/fullbench.md)
- tpp-std.c: the operators TLC computes in Java, on a public native API in
  tpp.h (tpp_define); CommunityModules' IOUtils, Json deserializers,
  Graphs, UndirectedGraphs, SequencesExt's SetToSeq and SVG (docs/std.md)
- action composition (\cdot, with -Dtlc2.tool.impl.Tool.cdot=true) and
  -Dk=v; fairness of the form <>[][A]_v and P => WF_v(A) with P constant
- under a VIEW, a property's actions are evaluated on the real steps; a
  property that is an instance's operator is named by the call
- the search drops what each quantifier's body and filter's test made
  (MCInnerSerial over 4 GB -> 0.47 GB), at 2-4% of the closure bench

2026-11-08 0.6.1:

- edge cases from tlaplus/Examples and TLC's own test models: instances,
  property splitting, ENABLED, configuration constants, tab columns,
  SUBSET and \subseteq, Bags, TLCGet and TLCSet, safety-like temporal
  properties, and TLC's message wherever a boolean, set or function is
  expected
- TLCExt: AssertError, AssertEq, TLCCache, TLCModelValue,
  TLCGetOrDefault, TLCNoOp, TLCGetAndSet; RealTime and Toolbox modules
- RandomSubset draws from up to 2^31 - 1 numbers without making the
  interval; Init draws on from the assumptions' generator
- a stored state takes one byte for a small number: half the memory for
  states of records (PaxosCommit 2.1 GB -> 1.1 GB)
- a state-level instance substitution is computed once per state
  (refinement bench 0.11 s -> 0.07 s)
- faster comparisons of sets and tuples, r.f, and standard operators
  through instances (Huang 66 s -> 43 s)
- computing initial states drops each candidate's garbage (MCBakery
  1.2 GB -> 0.4 GB)

2026-11-08 0.6.0:

- TLC 1.8.0 (d8fb231) is the oracle; every test is blessed by it, and
  tpp follows its messages, warnings, exit statuses, precedence, step
  labels, random draws and simulation
- ALIAS and POSTCONDITION

2026-11-07 0.5.1:

- make builds tpp profile-guided, 10 to 25% faster; make release removed
- builds without warnings under GCC 15
- examples/DieHard

2026-11-07 0.5.0:

- faster set operations, products, record and function sets, strings,
  constant sets and symmetry (partition 0.27 s -> 0.19 s, GameOfLife
  11.9 s -> 2.8 s, MCBakery 4.5 s -> 2.6 s)
- liveness checking takes 30% less memory and no longer leaks
- UNION S stays lazy as in TLC (MCDisruptor_MPMC now matches TLC)
- constant definitions and assumptions keep only their value
  (MCReachabilityTestAllGraphs 5 GB -> 3 MB)
- fixed: ENABLED recomputed constants, so a RandomElement could differ
- TLC's errors for infinite sets in states and fingerprint stack traces

2026-11-07 0.4.0:

- includes 0.3.0, never tagged
- -view, -userFile, -continue, -difftrace and -simulate file=FILE, also
  in the C API; -fp, -fpmem, -fpbits, -gzip and -cleanup are ignored
- random draws, TLCGet counters and simulation levels as TLC 2.19
- configuration checks, SANY's level rules and duplicate-definition
  warnings, as TLC and SANY
- edge cases from tlaplus/Examples and other public specs: lazy unions,
  recursive functions in actions, UNCHANGED through instances and
  parameters, VIEW with SYMMETRY, TLCSet("exit"), constant definitions
  as Init and Next
- tuples, sets, records, CASE arms and bound names of any number
- symmetry reduction 3x faster
- fixed undefined behavior found by the sanitizers on tlaplus/Examples
- tests/tla/Workers.tla models the parallel search

2026-11-06 0.2.0:

- -dump dot FILE, -nowarning; -metadir is ignored
- instances, the configuration, SYMMETRY and \A in actions as TLC treats
  them
- simulation checks temporal properties as TLC does
- Any, TLCSet, TLCGet
- more benchmarks: liveness, symmetry, partition, recursion, refinement

2026-11-06 0.1.0:

- first release: a TLA+ model checker that checks what TLC checks and
  prints what TLC 2.19 prints
- assumptions, invariants, action properties, deadlock and temporal
  properties under fairness; -workers N with one worker's output
- random simulation; TLC's error messages and exit statuses
- the C API (tpp.h)
- binaries for macOS, Linux and Windows (Cygwin; delete the bundled
  cygwin1.dll inside a Cygwin shell)
