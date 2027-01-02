CC = cc
CFLAGS = -O2 -std=c11 -Wall -Wextra -Wpedantic
LDLIBS = -lm
# Windows' main thread, with Cygwin or MinGW, has the stack its executable
# reserves, less than the 8 MB elsewhere: evaluation nests 5000 deep before
# TLC's StackOverflowError.
ifneq ($(filter CYGWIN% MINGW%,$(shell uname)),)
LDLIBS += -Wl,--stack,67108864
# A release ships no libgcc DLL beside the executable (#1569).
LDLIBS += -static-libgcc
endif
# AddressSanitizer hangs at startup on recent macOS; there, Guard Malloc
# catches overruns and use-after-free instead.
ifeq ($(shell uname),Darwin)
SANITIZERS = undefined
SANITIZE_ENV = DYLD_INSERT_LIBRARIES=/usr/lib/libgmalloc.dylib
# Guard Malloc gives each allocation pages of its own, never reused: the
# solver's many small ones run past the runners' memory limits.
SYM_ENV =
CLI_SANITIZE_ENV = $(SANITIZE_ENV)
else
# Leaks are checked as manyan_check returns, not at an exit from an error;
# AddressSanitizer's larger frames need more than 8 MB of stack for 5000
# nested definitions.
SANITIZERS = address,undefined
SANITIZE_DEFS = -DMANYAN_LEAK_CHECK
SANITIZE_ENV = ulimit -s 65536 && ASAN_OPTIONS=leak_check_at_exit=0
SYM_ENV = $(SANITIZE_ENV)
CLI_SANITIZE_ENV = ulimit -s 65536 && ASAN_OPTIONS=detect_leaks=1
endif
ifeq ($(shell uname),Linux)
LDLIBS += -pthread   # in libc itself only from glibc 2.34
endif
PREFIX ?= /usr/local
OBJDIR = .obj

# TLA+ tools 1.8.0, the oracle: commit 52a6ba2d8259 (its manifest's
# X-Git-Revision), released 2026-12-27. The v1.8.0 release's jar is rebuilt
# in place at upstream commits, so tests/tla_jar.py assembles it from parts
# at fixed URLs, each pinned by checksum: Central's snapshot of the commit
# (TLC's classes; kept until 2027-03-27, 90 days from its timestamp) and the
# libraries the release's jar bundles, from the commit's lib/. A part may name
# several URLs, A|B=SHA256, tried in turn: Central refuses some networks, and
# tlaplus-mc-standalone mirrors the snapshot's bytes.
TLA_REV = 52a6ba2d8259ab43c365cc525d4f36e4da2986c9
# By commit, so checkouts that share .obj on other pins keep their own.
TLA_JAR = $(OBJDIR)/tla/$(TLA_REV)/tla2tools.jar
TLA_LIB = https://raw.githubusercontent.com/tlaplus/tlaplus/$(TLA_REV)/tlatools/org.lamport.tlatools/lib
TLA_PARTS = \
  https://central.sonatype.com/repository/maven-snapshots/org/lamport/tla2tools/1.8.0-SNAPSHOT/tla2tools-1.8.0-20261227.015413-151.jar|https://github.com/soasme/tlaplus-mc-standalone/releases/download/tla2tools-20261227.015413-151/tla2tools-1.8.0-20261227.015413-151.jar=80ad3e6dc574d27d7596f3ac53fe973ffcb34c16d0199906856b09304ccf6060 \
  $(TLA_LIB)/gson/gson-2.14.0.jar=2cbd119bf1961c28788310963dc80ba65f58cdeec1dd139c8bdb1240faa2c36f \
  $(TLA_LIB)/javax.mail/mailapi-1.6.8.jar=7e48062979926440efc304514035bff83199d9fbb34470fbc6355f0827755914 \
  $(TLA_LIB)/javax.mail/smtp-1.6.8.jar=a4279756e05745caf682e89079516056d2be4fd4199590a508e498a4e8da9379 \
  $(TLA_LIB)/javax.mail/javax.activation_1.1.0.v201211130549.jar=89690179f5e4e8c0963efb1a18d43f852e5334bc0bb68337eea2e78d24aad360 \
  $(TLA_LIB)/prettier4j-0.3.2.jar=c798de2c5c19cb03ceb27b264c6a7e74bbd94e243f9a08b0f05906980369882f
# CommunityModules on TLC's class path, as tlaplus/Examples' CI puts it,
# give the modules of its names, such as IOUtils, their Java operators.
COMMUNITY_REV = 202612160103
COMMUNITY_SHA256 = 60d010f11a2711cd9848d52add7cee0493e235e6b67f00b078c594626cf48eb8
COMMUNITY = $(OBJDIR)/CommunityModules-$(COMMUNITY_REV)
JAVA ?= $(firstword $(wildcard /opt/homebrew/opt/openjdk/bin/java) java)
TLC_CP = $(abspath $(TLA_JAR)):$(abspath $(COMMUNITY)/modules.jar)
TLC = $(JAVA) -XX:+UseParallelGC -cp $(TLC_CP) tlc2.TLC
SANY = $(JAVA) -XX:+UseParallelGC -cp $(TLC_CP) tla2sany.SANY
# Apalache 0.63.0, the oracle of -symbolic, pinned by checksum; it runs
# on the same Java.
APALACHE_VERSION = 0.63.0
APALACHE_URL = https://github.com/apalache-mc/apalache/releases/download/v$(APALACHE_VERSION)/apalache-$(APALACHE_VERSION).tgz
APALACHE_SHA256 = a756e96af249bf33cd7629667a49472cb26ac8227c48583da139b414834d59df
APALACHE = $(OBJDIR)/apalache-$(APALACHE_VERSION)/bin/apalache-mc
# TLAPS, the oracle of `fuzz.py prove`: the binaries of its rolling
# 1.6.0 pre-release, which have no checksum to pin (tlapm --version names
# the commit).
TLAPS_ARCH = $(if $(findstring Darwin,$(shell uname)),arm64-darwin,x86_64-linux-gnu)
TLAPS_URL = https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/tlapm-1.6.0-pre-$(TLAPS_ARCH).tar.gz
TLAPS = $(OBJDIR)/tlaps-1.6.0-pre/tlapm/bin/tlapm
APALACHE_RUN = env $(if $(findstring /,$(JAVA)),JAVA_HOME=$(abspath $(dir $(JAVA))..)) JVM_ARGS=-Xmx2g $(abspath $(APALACHE))
APALACHE_JAVA = $(JAVA) -cp $(abspath $(dir $(APALACHE))../lib/apalache.jar)

.PHONY: all lib test test-full-disk test-too-deep test-verdicts test-corpus test-metamorphic test-release-sweep test-pyspec test-pyspec-ports pyspec-venv test-ir fuzz-ir test-spec test-jit test-jit-models test-comp fuzz-lower test-worker-death test-limits test-again test-claims test-decoded test-tlcfp test-recover test-mcp test-spec-oracle bless test-symbolic test-symbolic-oracle bless-symbolic test-typecheck test-typecheck-oracle bless-typecheck test-lint test-lint-oracle bless-lint test-fmt test-fmt-oracle bless-fmt test-tla test-tla-slow test-specs test-specs-tlc tla-tools wasm test-javascript test-rust site sanitize sanitize-linux fuzz fuzz-fmt fuzz-fmt-oracle fuzz-lint fuzz-lint-oracle fuzz-typecheck fuzz-sym fuzz-workers fuzz-oracle fuzz-sim fuzz-check fuzz-live fuzz-ltl fuzz-brute fuzz-while fuzz-minimize fuzz-prove test-sem proofs-sem mutants-sem mutants-spec fuzz-sem fuzz-grid fuzz-model fuzz-joints fuzz-model-simulate fuzz-model-symbolic fuzz-modules fuzz-layout fuzz-notation fuzz-config fuzz-traces fuzz-itf bench full-bench full-bench-symbolic etcd-bench install clean lint lint-fix fuzz-types fuzz-lets fuzz-kept test-kept test-vacuity test-tlasm test-tlasm-net test-backends test-backends-net test-proc test-signals test-parser lint-reset test-examples test-examples-slow etcd-example test-fpwidth test-orphans fuzz-tlasm fuzz-tlasm-libfuzzer test-fpstop test-wide test-state-base test-install test-bench-gate test-ftlc bless-ftlc test-docs test-tmpdirs fuzz-unpack-libfuzzer sanitize-net sanitize-cli test-rest sanitize-suites sanitize-recover

all: manyan

# ./manyan is profile-guided: the conformance suite is the training run,
# its processes adding to one raw profile (%m) that the merge then removes:
# one per process came to 800 MB a worktree.
# Without python3 to run it (or, with clang, llvm-profdata to merge the
# profile), ./manyan is a plain build.
PGO = $(abspath $(OBJDIR))/pgo
PYTHON = $(shell command -v python3)
# FTLC takes its profile's place from FTLC_PROFILE, not as either below does:
# a plain build.
ifneq ($(filter ftlc,$(shell $(CC) --version 2>/dev/null)),)
PGO_TOOLS =
else ifneq ($(findstring clang,$(shell $(CC) --version 2>/dev/null)),)
PROFDATA ?= $(shell command -v "$$($(CC) -print-prog-name=llvm-profdata)" 2>/dev/null)
PGO_TOOLS = $(and $(PYTHON),$(PROFDATA))
PGO_GEN = -fprofile-instr-generate
PGO_USE = -fprofile-instr-use=$(PGO)/manyan.profdata
PGO_MERGE = $(PROFDATA) merge -o $(PGO)/manyan.profdata $(PGO)/*.profraw && rm -f $(PGO)/*.profraw
else
PGO_TOOLS = $(PYTHON)
# gcc names a profile's file after the output, which the two builds differ in:
# -dumpdir gives both the same names, and a file not found stops the build,
# where it used to leave ./manyan without its profile.
PGO_GEN = -fprofile-generate -dumpdir $(PGO)/
PGO_USE = -fprofile-use -dumpdir $(PGO)/ -fprofile-partial-training -Werror=missing-profile
PGO_MERGE = true
endif
# Windows builds plainly, as it always has in effect: Cygwin's forked workers
# leave counts gcc refuses, and a profiled MinGW build's stack holds another
# depth of recursion than its tests expect.
ifneq ($(filter CYGWIN% MINGW%,$(shell uname)),)
PGO_TOOLS =
endif

# The library, libmanyan, and the manyan command over it.
LIB_SRC = manyan.c manyan-std.c manyan-comp.c
SRC = manyan-cli.c $(LIB_SRC)
HDR = manyan.h manyan-std.h manyan-safec.h manyan-comp.h

manyan: $(SRC) $(HDR)
ifeq ($(PGO_TOOLS),)
	$(CC) $(CFLAGS) $(CLI_CFLAGS) $(LDFLAGS) $(SRC) $(CLI_LIBS) $(LDLIBS) -o $@
else
	rm -rf $(PGO) && mkdir -p $(PGO)
	$(CC) $(CFLAGS) $(CLI_CFLAGS) $(PGO_GEN) $(LDFLAGS) $(SRC) $(CLI_LIBS) $(LDLIBS) -o $(PGO)/manyan
	LLVM_PROFILE_FILE=$(PGO)/%m.profraw $(PYTHON) tests/spec_runner.py $(PGO)/manyan > /dev/null
	$(PGO_MERGE)
	$(CC) $(CFLAGS) $(CLI_CFLAGS) $(PGO_USE) $(LDFLAGS) $(SRC) $(CLI_LIBS) $(LDLIBS) -o $@
endif

# The test scripts need Python 3.12 or later.
# make test is test-spec and TEST_REST: gates.yml runs them as separate jobs.
TEST_REST = test-verdicts test-corpus test-result test-again test-claims test-decoded test-tlcfp test-recover test-worker-death test-limits test-full-disk test-too-deep test-value-semantics test-mcp test-python test-pyspec test-symbolic test-typecheck test-lint test-fmt test-parser test-tla test-ir test-vacuity test-metamorphic test-release-sweep test-kept test-tlasm test-backends test-signals test-proc test-examples test-fpwidth test-orphans test-fpstop test-wide test-state-base test-install test-bench-gate test-docs test-tmpdirs test-workers
test: test-spec $(TEST_REST)
test-rest: $(TEST_REST)

# The -workers 4 pass prints what one worker does, but for tests that
# simulate, which TLC does not hold to that: spec_runner.py's one_worker.
test-spec: manyan
	python3 tests/prefetch.py ./manyan
	python3 tests/spec_runner.py ./manyan --strict --verbose
	python3 tests/spec_runner.py "./manyan -workers 4" --strict --verbose
	MANYAN_LAYOUT=lower python3 tests/spec_runner.py ./manyan --strict --only lower_
	rm -f $(OBJDIR)/served && mkdir -p $(OBJDIR)
	MANYAN_DIST_SERVED=$(CURDIR)/$(OBJDIR)/served python3 tests/spec_runner.py "python3 $(CURDIR)/tests/distributed.py $(CURDIR)/manyan" --strict --verbose
	awk '{ n += $$1 } END { print "workers expanded", n + 0, "states"; exit n == 0 }' $(OBJDIR)/served
	python3 tests/distributed_port.py ./manyan
	python3 tests/distributed_fpstop.py ./manyan
	python3 tests/distributed_refused.py ./manyan
	python3 tests/partitions.py ./manyan
	python3 tests/join_address.py ./manyan

# tests/corpus: an expression a case over the standard and CommunityModules'
# operators, with TLC's exit status and output. No Java.
test-corpus: manyan $(COMMUNITY)
	rm -rf $(OBJDIR)/community && mkdir -p $(OBJDIR)/community && unzip -q -j $(COMMUNITY)/modules.jar '*.tla' -d $(OBJDIR)/community
	python3 tests/corpus.py ./manyan --community $(OBJDIR)/community

# tests/verdicts.py: exit statuses against TLC's recorded ones, over shapes
# where a silent pass would hide and random liveness specifications. No Java.
test-verdicts: manyan
	python3 tests/verdicts.py ./manyan

# What a check found (ManyanOptions.result) is what it printed.
$(OBJDIR)/manyan-result: tests/result.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/result.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

$(OBJDIR)/manyan-cancel: tests/cancel.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/cancel.c $(LIB_SRC) $(LDLIBS) -o $@

$(OBJDIR)/manyan-host-signals: tests/host_signals.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/host_signals.c $(LIB_SRC) $(LDLIBS) -o $@

test-result: $(OBJDIR)/manyan-result $(OBJDIR)/manyan-cancel $(OBJDIR)/manyan-host-signals
	cd tests/cancel && ../../$(OBJDIR)/manyan-cancel
	cd tests/host_signals && ../../$(OBJDIR)/manyan-host-signals
	python3 tests/spec_runner.py $(OBJDIR)/manyan-result --strict
	python3 tests/spec_runner.py "$(OBJDIR)/manyan-result -workers 4 -result result.json" --strict

# The IR (manyan.h): a model built through its calls and checked, its
# misuse, the structs' layout kept (tests/abi.c), and every test of
# tests/spec made again through it, with the same output.
$(OBJDIR)/manyan-ir: tests/ir.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/ir.c $(LIB_SRC) $(LDLIBS) -o $@

$(OBJDIR)/manyan-abi: tests/abi.c $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) tests/abi.c -o $@

test-ir: manyan $(OBJDIR)/manyan-ir $(OBJDIR)/manyan-abi
	$(OBJDIR)/manyan-abi
	$(OBJDIR)/manyan-ir
	python3 tests/spec_runner.py ./manyan --ir --strict

# The IR's builder fed RUNS random programs of calls, under the sanitizers
# (tests/fuzz_ir.c is a libFuzzer target too, built with -DFUZZING).
$(OBJDIR)/fuzz-ir: tests/fuzz_ir.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) -O1 -g -fsanitize=$(SANITIZERS) -fno-sanitize-recover=all tests/fuzz_ir.c $(LIB_SRC) $(LDLIBS) -o $@

fuzz-ir: $(OBJDIR)/fuzz-ir
	$(SANITIZE_ENV) $(OBJDIR)/fuzz-ir tests/fuzz_ir/*
	$(SANITIZE_ENV) $(OBJDIR)/fuzz-ir $(RUNS) $(SEED)

# tlasm's parsers of the manifest and the lockfile on the seeds of
# tests/fuzz_tlasm, with the sanitizers; fuzz-tlasm-libfuzzer, which needs
# clang, then fuzzes each for FUZZ_TIME seconds, and keeps what crashes or
# hangs it in $(OBJDIR). On Linux fuzz-tlasm also checks for leaks of what is
# not the command's to free at its end (cli_release).
FUZZ_TIME ?= 60
$(OBJDIR)/fuzz-manifest $(OBJDIR)/fuzz-lock: tests/fuzz_tlasm.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) -O1 -g -fsanitize=$(SANITIZERS) -fno-sanitize-recover=all $(SANITIZE_DEFS) $(if $(filter %lock,$@),-DFUZZ_LOCK) tests/fuzz_tlasm.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

fuzz-tlasm: $(OBJDIR)/fuzz-manifest $(OBJDIR)/fuzz-lock
	$(SANITIZE_ENV) $(OBJDIR)/fuzz-manifest tests/fuzz_tlasm/manifest/*
	$(SANITIZE_ENV) $(OBJDIR)/fuzz-lock tests/fuzz_tlasm/lock/*

fuzz-tlasm-libfuzzer:
	mkdir -p $(OBJDIR)/corpus-manifest $(OBJDIR)/corpus-lock
	set -e; for t in manifest lock; do \
	  flag=; [ $$t = lock ] && flag=-DFUZZ_LOCK; \
	  clang $(CFLAGS) -O1 -g -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all -DFUZZING $$flag tests/fuzz_tlasm.c manyan-std.c manyan-comp.c $(LDLIBS) -o $(OBJDIR)/libfuzz-$$t; \
	  ASAN_OPTIONS=detect_leaks=0 $(OBJDIR)/libfuzz-$$t -max_total_time=$(FUZZ_TIME) -timeout=20 -rss_limit_mb=4096 -close_fd_mask=2 -print_final_stats=1 -artifact_prefix=$(OBJDIR)/$$t- $(OBJDIR)/corpus-$$t tests/fuzz_tlasm/$$t; \
	done

# A second check in one process prints what a first does, every global reset.
$(OBJDIR)/manyan-again: tests/again.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/again.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

test-again: lint-reset $(OBJDIR)/manyan-again
	python3 tests/spec_runner.py $(OBJDIR)/manyan-again --strict
	python3 tests/spec_runner.py "$(OBJDIR)/manyan-again -workers 4" --strict
	python3 tests/symbolic_runner.py $(OBJDIR)/manyan-again --strict
	python3 tests/typecheck_runner.py $(OBJDIR)/manyan-again --strict
	python3 tests/lint_runner.py $(OBJDIR)/manyan-again --strict
	python3 tests/fmt_runner.py $(OBJDIR)/manyan-again --strict

# Every level expanded by the workers, however small: tests/pairs' engine of
# -workers, whose models have a few states a level.
$(OBJDIR)/manyan-parallel: $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) -DPARALLEL_LEVEL=1 $(SRC) $(LDLIBS) -o $@

# The decoded states' slots do not run together (tests/decoded.c).
$(OBJDIR)/manyan-decoded: tests/decoded.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/decoded.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

test-decoded: $(OBJDIR)/manyan-decoded
	$(OBJDIR)/manyan-decoded

# TLC's fingerprint, several bytes at a time, is the one that takes them one at a time (tests/tlcfp.c).
$(OBJDIR)/manyan-tlcfp: tests/tlcfp.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/tlcfp.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

test-tlcfp: $(OBJDIR)/manyan-tlcfp
	$(OBJDIR)/manyan-tlcfp

# A claim table of 2^12 and results of 2^16 bytes, which levels outgrow:
# each is expanded in parts that fit, by the workers, its states as one
# process finds them.
$(OBJDIR)/manyan-claims: tests/claims.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/claims.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

$(OBJDIR)/manyan-orphans: tests/orphans.c $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) tests/orphans.c manyan-std.c manyan-comp.c $(LDLIBS) -o $@

test-orphans: $(OBJDIR)/manyan-orphans
	$(OBJDIR)/manyan-orphans

test-claims: manyan $(OBJDIR)/manyan-claims
	python3 tests/spec_runner.py "$(OBJDIR)/manyan-claims -workers 4" --strict
	cd tests/claims && ../../$(OBJDIR)/manyan-claims -given-back -workers 4 Subsets.tla > /dev/null 2> given-back.out; \
		status=$$?; out=$$(cat given-back.out); rm -f given-back.out; \
		test $$status = 0 && test "$$out" = "given back 0" || { echo "test-claims: exit $$status, $$out"; exit 1; }
	cd tests/claims && start=$$(date +%s) && ../../manyan -workers 2 Narrow.tla > /dev/null && test $$(( $$(date +%s) - start )) -lt 4 \
		|| { echo "test-claims: Narrow took 4 s or more, or failed"; exit 1; }
	@echo "claims                     ok"

# The library built to link at run time, as the Python
# package's check() loads them.
SOEXT = $(if $(findstring Darwin,$(shell uname)),dylib,so)
LIB = libmanyan.$(SOEXT)
lib: $(LIB)
ifeq ($(SOEXT),dylib)
# Room for install to name it by a longer PREFIX.
$(LIB): LDFLAGS += -Wl,-headerpad_max_install_names
endif
$(LIB): $(LIB_SRC) $(HDR)
	$(CC) $(CFLAGS) -shared -fPIC $(LDFLAGS) $(LIB_SRC) $(LDLIBS) -o $@

# A check killed after a checkpoint goes on from it with -recover.
test-recover: manyan
	python3 tests/recover_runner.py ./manyan

# A worker killed ends the check with an error, instead of a hang.
test-worker-death: manyan
	python3 tests/worker_death.py ./manyan

# A check past -timeout or -memory ends itself, wherever it is.
test-limits: manyan
	python3 tests/limits.py ./manyan

# Each output, where writing it fails as on a full disk.
test-full-disk: manyan
	python3 tests/full_disk.py ./manyan

# Inputs nested past the stack end with TLC's StackOverflowError.
test-too-deep: manyan
	python3 tests/too_deep.py ./manyan

# -memory whatever Linux's /proc gives, as tests/proc.c reads it (Linux only).
# SIGTERM and SIGINT leave no scratch directory (tlasm, -backend, -join).
test-signals: manyan
	python3 tests/signals.py ./manyan

test-proc:
	python3 tests/proc_memory.py .

# bench/compare.py fails a run slower than its base (#1768).
test-bench-gate:
	python3 tests/bench_gate.py

# -fpwidth, on a build that keeps 16 bits of a state's fingerprint.
$(OBJDIR)/manyan-fp16: $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) -DMANYAN_FP_BITS=16 $(SRC) $(LDLIBS) -o $@

test-fpwidth: manyan $(OBJDIR)/manyan-fp16
	python3 tests/fpwidth.py ./manyan $(OBJDIR)/manyan-fp16

test-fpstop: manyan
	python3 tests/fpstop.py ./manyan

# State parents past 2^32: a build that keeps each with that added.
$(OBJDIR)/manyan-wide: $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) -DMANYAN_PARENT_BIAS=0x500000000LL $(SRC) $(LDLIBS) -o $@

test-wide: $(OBJDIR)/manyan-wide
	python3 tests/spec_runner.py $(OBJDIR)/manyan-wide
	python3 tests/recover_runner.py $(OBJDIR)/manyan-wide

# State numbers past 2^32: a build in which -fpstop numbers its states from
# there, where a number cut to 32 bits is no state's and its use aborts.
$(OBJDIR)/manyan-base: $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) $(LDFLAGS) -DMANYAN_STATE_BASE=0x100000000LL $(SRC) $(LDLIBS) -o $@

test-state-base: $(OBJDIR)/manyan-base
	FPSTOP_STATE_BASE=1 python3 tests/fpstop.py $(OBJDIR)/manyan-base

# -mcp's server: each tool, through one session.
test-value-semantics: manyan
	python3 tests/value_semantics.py ./manyan

# Generated modules, read or refused as SANY does (tests/parser_spec.py).
test-parser: manyan
	python3 tests/parser_spec.py ./manyan

test-mcp: manyan
	python3 tests/mcp.py ./manyan

# tlasm's -add, -remove, -lock and -sync (docs/tlasm.md), on git repositories the
# test makes; test-tlasm-net also CommunityModules from GitHub.
test-tlasm: manyan $(COMMUNITY)
	python3 tests/tlasm.py ./manyan --community $(COMMUNITY)

# A tlasm client's conformance suite, run on Manyan's own (tests/tlasm-conformance/README.md).
.PHONY: test-tlasm-conformance
test-tlasm-conformance: manyan
	MANYAN=$(abspath manyan) tests/tlasm-conformance/run.sh tests/tlasm-conformance/adapters/manyan

test-tlasm-net: manyan
	python3 tests/tlasm.py ./manyan --net

# -backend's checker manager (docs/backends.md), on a fake index of fake checkers;
# test-backends-net also tlc-rs from the real release.
test-backends: manyan
	python3 tests/backends.py ./manyan
	python3 tests/backend_registry.py ./manyan

test-backends-net: manyan
	python3 tests/backends.py ./manyan --net

# The Python package's run(), on this executable, and its check(), on this library.
test-python: manyan $(LIB)
	MANYAN_LIB=$(abspath $(LIB)) python3 python/test_manyan.py

# examples/pyspec, a front end in Python syntax: its tests on this library, then ty on its code.
# pytest and ty come from uv, into a venv under $(OBJDIR).
PYSPEC_VENV = $(OBJDIR)/pyspec-venv
# Pinned, so that a new release of either cannot fail every gate.
PYSPEC_TOOLS = pytest==9.2.0 ty==1.5.0
PYSPEC_BIN ?= $(abspath manyan)
PYSPEC_LIB ?= $(abspath $(LIB))
PYSPEC_PYTEST = cd examples/pyspec && MANYAN_LIB=$(PYSPEC_LIB) MANYAN=$(PYSPEC_BIN) $(abspath $(PYSPEC_VENV))/bin/pytest -q -p no:cacheprovider
pyspec-venv:
	@test -d $(PYSPEC_VENV) || uv venv -q $(PYSPEC_VENV)
	@uv pip install -q --python $(PYSPEC_VENV) $(PYSPEC_TOOLS)

test-pyspec: manyan $(LIB) pyspec-venv
	$(PYSPEC_PYTEST)
	cd examples/pyspec && $(abspath $(PYSPEC_VENV))/bin/ty check --python $(abspath $(PYSPEC_VENV)) --extra-search-path ../../python

# Every port of a tlaplus/Examples model against its original, fetched at the commit
# tests/test_ports.py names. test-pyspec runs only those whose originals are in the tree.
# PYSPEC_BINARIES=1 also builds every port as a binary, not only the few test_binary.py names.
# PYSPEC_SHARD=2/4 runs the second of four parts of the tests (conftest.py).
PYSPEC_EXAMPLES_REV = ca168055339d5cbcee95b7eefcb97c1ee59f9914
PYSPEC_EXAMPLES = $(OBJDIR)/Examples-$(PYSPEC_EXAMPLES_REV)
$(PYSPEC_EXAMPLES):
	rm -rf $@.tmp && git init -q $@.tmp
	git -C $@.tmp fetch -q --depth 1 https://github.com/tlaplus/Examples $(PYSPEC_EXAMPLES_REV)
	git -C $@.tmp checkout -q FETCH_HEAD && mv $@.tmp $@

# TLAPS's modules, which some originals extend for their proofs, each with its SHA-256.
PYSPEC_TLAPM_REV = c8ddc44a80b621989f96a9ee2c371301c52b109f
PYSPEC_LIBRARY = $(OBJDIR)/tlaps-library-$(PYSPEC_TLAPM_REV)-5
PYSPEC_PROOFS = TLAPS:9afe54984062748a0568966434cc0945d682f8cd89fdbc38f73b5579751b0c55 \
	FiniteSetTheorems:484bf0f9ab6a69ef45f7282f7f92dcf1e6ae139e44117b0d5a4427635818e773 \
	WellFoundedInduction:6f2f274c2e987d1edcf004d8e37b053f1f82b912e66d6a51bae0af8012ddcbec \
	NaturalsInduction:08f52420cdaaf11292ed366782b5ce5b596bb7cbe789526a1cfd8806dbf98624 \
	SequenceTheorems:1fdbed9077bba9db329e499535be29f8d2e6fba3a2b338e364c3b0ec56596bf9
$(PYSPEC_LIBRARY):
	rm -rf $@.tmp && mkdir -p $@.tmp
	for m in $(PYSPEC_PROOFS); do f=$@.tmp/$${m%:*}.tla; \
		curl -fsSL -o $$f https://raw.githubusercontent.com/tlaplus/tlapm/$(PYSPEC_TLAPM_REV)/library/$${m%:*}.tla && \
		echo "$${m#*:}  $$f" | shasum -a 256 -c - || exit 1; done
	mv $@.tmp $@

test-pyspec-ports: manyan $(LIB) pyspec-venv $(PYSPEC_EXAMPLES) $(PYSPEC_LIBRARY) $(COMMUNITY)
	export PYSPEC_EXAMPLES=$(abspath $(PYSPEC_EXAMPLES)) PYSPEC_LIBRARY=$(abspath $(PYSPEC_LIBRARY)):$(abspath $(COMMUNITY)) && $(PYSPEC_PYTEST) tests/test_ports.py tests/test_forms.py tests/test_binary.py

# The oracle must agree with every expected output, but where a test's
# semantics line says it is wrong (docs/standards/output.md, 2).
# The suite with -jit, each check compiled as it starts: the same reports.
test-jit: manyan
	MANYAN_JIT_AFTER=0 python3 tests/spec_runner.py "./manyan -jit" --strict
	MANYAN_COMP_WAIT=1 MANYAN_JIT_AFTER=0 python3 tests/spec_runner.py "./manyan -jit" --strict --memory 3000
	python3 tests/lowered.py "./manyan -jit"
	python3 tests/spec_runner.py "./manyan -jit-check" --strict
	python3 tests/jit_check.py ./manyan
	python3 tests/jit_memory.py ./manyan
	cd specs/init-enum && MANYAN_COMP_WAIT=1 MANYAN_JIT_AFTER=0 ../../manyan -jit -config InitEnum.cfg InitEnum | grep -q 'No error has been found'

# -jit-check on the Replication models, which DIR (the models' specifications
# directory) holds: no difference, and the engine's counts.
test-jit-models: manyan
	python3 tests/jit_check_models.py ./manyan $(DIR)

# -jit's suite by its old name, until -comp goes.
test-comp: test-jit

# Lowered code against the engine, step for step, on random models.
fuzz-lower: manyan
	python3 tests/lower_diff.py ./manyan --runs $(RUNS) --seed $(SEED)

test-spec-oracle: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/spec_runner.py ./manyan --strict --oracle "$(TLC)"

# Rewrite the expected outputs from Manyan (after adding a test, or with a
# new version of the output specification), cross-checked by the oracle.
bless: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/spec_runner.py ./manyan --oracle "$(TLC)" --bless $(if $(ONLY),--only $(ONLY))

# -symbolic against Apalache: the outcome of each test in tests/symbolic.
test-symbolic: manyan
	python3 tests/symbolic_runner.py ./manyan --strict
	python3 tests/symbolic_wide.py ./manyan

test-symbolic-oracle: manyan $(APALACHE)
	python3 tests/symbolic_runner.py ./manyan --strict --oracle "$(APALACHE_RUN)"

bless-symbolic: manyan $(APALACHE)
	python3 tests/symbolic_runner.py ./manyan --oracle "$(APALACHE_RUN)" --bless $(if $(ONLY),--only $(ONLY))

# -typecheck against Apalache: the outcome of each test in tests/typecheck.
test-typecheck: manyan
	python3 tests/typecheck_runner.py ./manyan --strict
	python3 tests/types_standard.py

test-typecheck-oracle: manyan $(APALACHE)
	python3 tests/typecheck_runner.py ./manyan --strict --oracle "$(APALACHE_JAVA)"

bless-typecheck: manyan $(APALACHE)
	python3 tests/typecheck_runner.py ./manyan --oracle "$(APALACHE_JAVA)" --bless $(if $(ONLY),--only $(ONLY))

# The runs tests/release_sweep.py found to differ between releases that
# test-spec does not make.
test-release-sweep: manyan
	python3 tests/release_sweep.py --check ./manyan

# The liveness checker against itself: rewrites of the tests' models whose
# verdicts are known from the models' own.
test-metamorphic: manyan
	python3 tests/metamorphic_live.py ./manyan

# -lint against SANY: syntax, semantics, levels and warnings in tests/lint.
# -vacuity: a part it says no step comes of, replaced by FALSE, changes nothing.
test-vacuity: manyan
	python3 tests/vacuity_mutate.py ./manyan tests/spec/checking/vacuity*.tla --strict

test-lint: manyan
	python3 tests/lint_runner.py ./manyan --strict

test-lint-oracle: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/lint_runner.py ./manyan --strict --oracle "$(SANY)"

bless-lint: $(TLA_JAR) $(COMMUNITY)
	python3 tests/lint_runner.py ./manyan --oracle "$(SANY)" --bless $(if $(ONLY),--only $(ONLY))

# -fmt: canonical layout, idempotence, and SANY validity in tests/fmt.
test-fmt: manyan
	python3 tests/fmt_runner.py ./manyan --strict

test-fmt-oracle: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fmt_runner.py ./manyan --strict --oracle "$(SANY)"

bless-fmt: manyan
	python3 tests/fmt_runner.py ./manyan --bless $(if $(ONLY),--only $(ONLY))

$(TLAPS):
	rm -rf $(OBJDIR)/tlaps-1.6.0-pre && mkdir -p $(OBJDIR)/tlaps-1.6.0-pre
	curl -fsSL $(TLAPS_URL) | tar xz -C $(OBJDIR)/tlaps-1.6.0-pre
	touch $@

$(APALACHE):
	mkdir -p $(OBJDIR)
	curl -fsSL -o $(OBJDIR)/apalache.tgz.tmp $(APALACHE_URL)
	echo "$(APALACHE_SHA256)  $(OBJDIR)/apalache.tgz.tmp" | shasum -a 256 -c -
	tar xzf $(OBJDIR)/apalache.tgz.tmp -C $(OBJDIR) && rm $(OBJDIR)/apalache.tgz.tmp
	touch $@

test-tla: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/tla_check.py ./manyan --tlc "$(TLC)"

# The design specs in specs/: each config must pass in Manyan, and print as TLC prints it.
test-specs: manyan
	python3 specs/test_check.py ./manyan
	python3 specs/check.py ./manyan

# TLC with a thread stack of 16 MB: specs/init-enum's RECURSIVE counter is
# deep, and with the default stack TLC overflows on it in a quarter to half
# of the runs, the JIT's state deciding (#1984).
test-specs-tlc: manyan $(TLA_JAR) $(COMMUNITY)
	python3 specs/check.py ./manyan --tlc "$(JAVA) -Xss16m -XX:+UseParallelGC -cp $(TLC_CP) tlc2.TLC"

# Also the models named MCSlow*: minutes each, in TLC and in Manyan.
test-tla-slow: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/tla_check.py ./manyan --tlc "$(TLC)" --slow

tla-tools: $(TLA_JAR) $(COMMUNITY)
# Checked each time: a jar left from before the pin moved is built again.
$(TLA_JAR): FORCE
	@mkdir -p $(dir $@)
	@python3 tests/tla_jar.py $@ $(TLA_REV) $(foreach part,$(TLA_PARTS),'$(part)')
FORCE:

# FTLC (https://ftlc.sh), a second compiler, with plugins that analyse the
# code as they compile it: KRAMPUS (memory trouble). Linux on x86-64 alone.
# The release's binary, its source (which the plugins build into) and KRAMPUS
# are pinned.
FTLC_VERSION = 0.6.1
FTLC_SHA256 = f56505e5a38926543695e3bebd81381c1316384a6386f5229e3ba3570633ccee
FTLC_REV = a7bc9d71f1ce9a68d298d2e1794a944967b900c3
KRAMPUS_REV = 38c6468a95cf2c60abac8f66fee037e0347cbd51
# The plugins built into FTLC, and the files compiled along that turn them
# on, both under its source's plugins/.
FTLC_PLUGINS = krampus/safe.cpp
FTLC_SWITCHES = krampus/on.cpp
FTLC_DIR = $(OBJDIR)/ftlc-$(FTLC_VERSION)
KRAMPUS = $(OBJDIR)/krampus-$(KRAMPUS_REV)
FTLC_REPORT = $(OBJDIR)/ftlc-report.txt
FTLC_COMPILE = FTLC_NOCACHE=1 $(FTLC_DIR)/ftlc-plugins $(filter-out -W%,$(CFLAGS)) \
	$(addprefix $(FTLC_DIR)/src/plugins/,$(FTLC_SWITCHES)) --all-warnings

$(FTLC_DIR)/ftlc:
	mkdir -p $(FTLC_DIR)
	curl -fsSL -o $@.tmp https://github.com/rysana-os/ftlc/releases/download/$(FTLC_VERSION)/ftlc-x64-linux
	echo "$(FTLC_SHA256)  $@.tmp" | sha256sum -c -
	chmod +x $@.tmp && mv $@.tmp $@

$(KRAMPUS)/on.cpp:
	git init -q $(KRAMPUS)
	git -C $(KRAMPUS) fetch -q --depth 1 https://github.com/chadbrewbaker/krampus $(KRAMPUS_REV)
	git -C $(KRAMPUS) checkout -qf FETCH_HEAD

$(FTLC_DIR)/ftlc-plugins: $(FTLC_DIR)/ftlc $(KRAMPUS)/on.cpp Makefile
	git init -q $(FTLC_DIR)/src
	git -C $(FTLC_DIR)/src fetch -q --depth 1 https://github.com/rysana-os/ftlc $(FTLC_REV)
	git -C $(FTLC_DIR)/src checkout -qf FETCH_HEAD
	ln -sfn $(abspath $(KRAMPUS)) $(FTLC_DIR)/src/plugins/krampus
	printf '#include "%s"\n' $(FTLC_PLUGINS) > $(FTLC_DIR)/src/plugins/ftlc_plugins.inc
	FTLC=$(abspath $(FTLC_DIR)/ftlc) sh $(FTLC_DIR)/src/plugins/build.sh
	mv $(FTLC_DIR)/src/ftlc-plugins $@

# The compile writes the plugins' report. A file with a result nobody looks
# at comes first: no warning there would mean the plugins are off.
$(OBJDIR)/manyan-ftlc: $(SRC) $(HDR) $(FTLC_DIR)/ftlc-plugins
	printf '#include <stdio.h>\nint main(void) { FILE *f = fopen("f", "w"); fclose(f); }\n' > $(OBJDIR)/ftlc-canary.c
	$(FTLC_COMPILE) $(OBJDIR)/ftlc-canary.c -o $(OBJDIR)/ftlc-canary 2>&1 | grep -q 'result of `fclose`'
	$(FTLC_COMPILE) $(SRC) $(LDLIBS) -o $@ 2> $(FTLC_REPORT) || { cat $(FTLC_REPORT); exit 1; }

test-ftlc: $(OBJDIR)/manyan-ftlc
	python3 tests/spec_runner.py $(OBJDIR)/manyan-ftlc --strict
	python3 tests/spec_runner.py "$(OBJDIR)/manyan-ftlc -workers 4" --strict
	python3 tests/ftlc_report.py $(FTLC_REPORT) tests/ftlc_baseline.txt

bless-ftlc: $(OBJDIR)/manyan-ftlc
	python3 tests/ftlc_report.py $(FTLC_REPORT) tests/ftlc_baseline.txt --bless

$(OBJDIR)/manyan-sanitize: $(SRC) $(HDR)
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) -O1 -g -fsanitize=$(SANITIZERS) -fno-sanitize-recover=all $(SANITIZE_DEFS) $(SRC) $(LDLIBS) -o $@

# sanitize is sanitize-cli, sanitize-suites and sanitize-recover: gates.yml runs
# them as separate jobs, and sanitize-recover in shards (RECOVER_SHARD=I/N).
sanitize: sanitize-cli sanitize-suites sanitize-recover
sanitize-suites: $(OBJDIR)/manyan-sanitize
	$(SANITIZE_ENV) python3 tests/spec_runner.py $(OBJDIR)/manyan-sanitize --strict --memory 2000   # ASan's shadow: lncheck_final_large is past 1000 MB
	$(SYM_ENV) python3 tests/symbolic_runner.py $(OBJDIR)/manyan-sanitize --strict --memory 4000   # ASan's shadow: MC_ERC20 is past 1000 MB
	$(SANITIZE_ENV) python3 tests/typecheck_runner.py $(OBJDIR)/manyan-sanitize --strict --memory 2000   # ASan's shadow
	$(SANITIZE_ENV) python3 tests/lint_runner.py $(OBJDIR)/manyan-sanitize --strict --memory 2000   # ASan's shadow
	$(SANITIZE_ENV) python3 tests/fmt_runner.py $(OBJDIR)/manyan-sanitize --strict
sanitize-recover: $(OBJDIR)/manyan-sanitize
	$(SANITIZE_ENV) python3 tests/recover_runner.py $(OBJDIR)/manyan-sanitize

# Mutated models must not crash the sanitized build; random expressions
# must print as TLC prints them; so must random simulations of the models.
# RUNS and SEED choose how many and which.
RUNS ?= 1000
SEED ?= 1
fuzz: $(OBJDIR)/manyan-sanitize
	$(SANITIZE_ENV) python3 tests/fuzz.py crash $(OBJDIR)/manyan-sanitize --runs $(RUNS) --seed $(SEED)

fuzz-fmt: $(OBJDIR)/manyan-sanitize
	$(SANITIZE_ENV) python3 tests/fuzz.py fmt $(OBJDIR)/manyan-sanitize --runs $(RUNS) --seed $(SEED)

fuzz-fmt-oracle: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py fmt ./manyan --sany "$(SANY)" --runs $(RUNS) --seed $(SEED)

fuzz-lint: $(OBJDIR)/manyan-sanitize
	$(SANITIZE_ENV) python3 tests/fuzz.py lint $(OBJDIR)/manyan-sanitize --runs $(RUNS) --seed $(SEED)

fuzz-lint-oracle: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py lint ./manyan --sany "$(SANY)" --runs $(RUNS) --seed $(SEED)

fuzz-typecheck: $(OBJDIR)/manyan-sanitize
	$(SANITIZE_ENV) python3 tests/fuzz.py typecheck $(OBJDIR)/manyan-sanitize --runs $(RUNS) --seed $(SEED)

fuzz-types: manyan $(APALACHE)
	python3 tests/fuzz_types.py ./manyan --oracle "$(APALACHE_JAVA)" --runs $(RUNS) --seed $(SEED)

fuzz-sym: $(OBJDIR)/manyan-sanitize
	$(SYM_ENV) python3 tests/fuzz.py sym $(OBJDIR)/manyan-sanitize --runs $(RUNS) --seed $(SEED)

# The same in Debian, with Docker, for a machine whose sanitizers find no
# leaks, as macOS's; its build apart from this one's.
sanitize-linux:
	docker run --rm -v "$(CURDIR)":/src -w /src debian:bookworm-slim sh -c \
	  'apt-get update -qq && apt-get install -y -qq gcc make python3 perl curl ca-certificates >/dev/null && \
	   make sanitize fuzz OBJDIR=.obj/linux RUNS=$(RUNS) SEED=$(SEED)'

fuzz-prove: manyan $(TLAPS)
	python3 tests/fuzz.py prove ./manyan --tlapm $(TLAPS) --runs $(RUNS) --seed $(SEED)

# The reference, and the proofs about it.
SEM = .lake/build/bin/manyan-sem
$(SEM): lean/*.lean lean/Manyanlib/*.lean lean/Manyanlib/Ref/*.lean lean/Manyanlib/Ref/Spec/*.lean lakefile.toml
	lake build manyan-sem

# The proofs, built whenever manyan-sem is tested: lake rebuilds only what changed.
# lean/Manyanlib/Ref/Audit.lean imports each proof and fails if a headline theorem rests on
# an axiom beyond Lean's three (a sorry, native_decide or implemented_by).
# Manyanlib is the library's API over them; lake test builds ManyanlibTest, a client of it,
# and each ```lean block of the docs must compile against it.
proofs-sem: $(TLA_JAR)
	lake build Manyanlib.Ref.Audit Manyanlib && lake test
	python3 tests/lean_snippets.py
	python3 bench/tlapsbench/test_count.py
	python3 tests/ref_modules.py $(TLA_JAR)

# manyan-sem trace on traces TLC prints and ITF: each line of tests/ref/cases is
# a module M, a trace T and maybe a universe U; M.TU.out what manyan-sem prints. manyan-sem model
# on each line of tests/ref/models, a module M and maybe a universe U; MU.model.out,
# and on LibraryPath, whose module is in the directory -DTLA-Library names
# (without it, LibraryPath.nolib.out: a module not found is an error).
# manyan-sem proof of each trace without a universe; trace-proofs.out.
# manyan-sem validate and manyan-sem next on each line of tests/ref/validates, a module M and a trace T:
# M.T.validate.out, M.T.next.out; manyan-sem proof -validate and -next of each, validate-proofs.out.
# manyan-sem on each expression of tests/ref/exprs; exprs.out its values; manyan-sem proof -values, exprs.proofs.out.
# Then what tests/spec expects: its traces, its models' verdicts, the values it prints.
test-sem: $(SEM) proofs-sem
	@cd tests/ref && fail=0; while read -r m t u; do \
	  ../../$(SEM) trace $$m.tla $$m.cfg $$t $$u | diff -u $$m.$$t$$u.out - || fail=1; \
	done < cases; while read -r m u; do \
	  ../../$(SEM) model $$m.tla $$m.cfg $$u | diff -u $$m$$u.model.out - || fail=1; \
	done < models; ../../$(SEM) model -DTLA-Library=lib LibraryPath.tla LibraryPath.cfg | diff -u LibraryPath.model.out - || fail=1; \
	../../$(SEM) model LibraryPath.tla LibraryPath.cfg 2>&1 | diff -u LibraryPath.nolib.out - || fail=1; \
	while read -r m u; do [ -z "$$u" ] && { echo "$$m"; ../../$(SEM) proof $$m.tla $$m.cfg; }; \
	done < models | diff -u proofs.out - || fail=1; \
	while read -r m t u; do [ -z "$$u" ] && { echo "$$m $$t"; ../../$(SEM) proof $$m.tla $$m.cfg $$t; }; \
	done < cases | diff -u trace-proofs.out - || fail=1; while read -r m t; do for c in validate next; do \
	  ../../$(SEM) $$c $$m.tla $$m.cfg $$t 2>&1 | diff -u $$m.$$t.$$c.out - || fail=1; done; \
	done < validates; while read -r m t; do echo "$$m $$t"; for c in validate next; do \
	  ../../$(SEM) proof -$$c $$m.tla $$m.cfg $$t; done; \
	done < validates | diff -u validate-proofs.out - || fail=1; ../../$(SEM) < exprs | diff -u exprs.out - || fail=1; \
	../../$(SEM) proof -values < exprs | diff -u exprs.proofs.out - || fail=1; \
	cut -f1 exprs | ../../$(SEM) print > /dev/null || fail=1; \
	../../$(SEM) print < prints | diff -u prints.out - || fail=1; exit $$fail
	$(SEM) print $$(git ls-files '*.tla' ':!tests/lint')
	python3 tests/ref_sany.py $(SEM)
	python3 tests/ref_spec.py $(SEM)
	python3 tests/ref_model_spec.py $(SEM)
	python3 tests/ref_values_spec.py $(SEM)
	tests/prove/check.sh $(SEM)

# manyan-sem with a plausible bug in each mutant: tests/ref must catch each.
mutants-sem: $(SEM)
	python3 tests/ref_mutants.py

# The definition manyan-sem is proved against with a plausible bug in each
# mutant: a theorem must catch each.
mutants-spec:
	python3 tests/ref_spec_mutants.py

fuzz-sem: manyan $(SEM)
	python3 tests/fuzz.py sem ./manyan --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-grid: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py grid ./manyan --tlc "$(TLC)" --sem $(SEM)

fuzz-model: manyan $(SEM)
	python3 tests/fuzz.py model ./manyan --sem $(SEM) --runs $(RUNS) --seed $(SEED)

# Features forced together, errors in them, three referees: the engine,
# manyan-sem and TLC (tests/fuzz_joints.py).
fuzz-joints: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	rm -rf $(OBJDIR)/community && mkdir -p $(OBJDIR)/community && unzip -q -j $(COMMUNITY)/modules.jar '*.tla' -d $(OBJDIR)/community
	python3 tests/fuzz_joints.py ./manyan --sem $(SEM) --tlc "$(TLC)" --library $(OBJDIR)/community --runs $(RUNS) --seed $(SEED) --keep $(OBJDIR)/joints

fuzz-model-simulate: manyan $(SEM)
	python3 tests/fuzz.py model ./manyan --sem $(SEM) --simulate --runs $(RUNS) --seed $(SEED)

fuzz-model-symbolic: manyan $(SEM)
	python3 tests/fuzz.py model ./manyan --sem $(SEM) --symbolic --runs $(RUNS) --seed $(SEED)

fuzz-modules: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py modules ./manyan --tlc "$(TLC)" --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-layout: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py layout ./manyan --tlc "$(TLC)" --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-notation: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py notation ./manyan --tlc "$(TLC)" --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-config: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py config ./manyan --tlc "$(TLC)" --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-traces: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py traces ./manyan --tlc "$(TLC)" --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-itf: manyan $(SEM)
	python3 tests/fuzz.py itf ./manyan --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-oracle: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py diff ./manyan --tlc "$(TLC)" --runs $(RUNS) --seed $(SEED)

fuzz-sim: manyan $(SEM) $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py sim ./manyan --tlc "$(TLC)" --sem $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-check: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py check ./manyan --tlc "$(TLC)" --runs $(RUNS) --seed $(SEED)

fuzz-live: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz.py live ./manyan --tlc "$(TLC)" --runs $(RUNS) --seed $(SEED)

fuzz-ltl: manyan $(SEM)
	python3 tests/fuzz_ltl.py ./manyan $(SEM) --runs $(RUNS) --seed $(SEED)

fuzz-brute: manyan
	python3 tests/fuzz_brute.py ./manyan --runs $(RUNS) --seed $(SEED)

fuzz-while: manyan
	python3 tests/fuzz_while.py ./manyan $(RUNS)

fuzz-minimize: manyan $(SEM)
	python3 tests/fuzz_minimize.py ./manyan $(SEM) $(RUNS)

# BASE, an older engine: what it checks as TLC and this one does not is told apart.
fuzz-lets: manyan $(TLA_JAR) $(COMMUNITY)
	python3 tests/fuzz_lets.py ./manyan --tlc "$(TLC)" $(if $(BASE),--base $(BASE)) --runs $(RUNS) --seed $(SEED)

# Values the engine keeps: each model, and the same with its expressions moved
# into operators, LETs, instances and LAMBDAs, must check alike. KEPT_SEEDS are
# models that differ with one of the guards on a kept value or a level removed.
KEPT_SEEDS = 914,995,1048,1371,1544,3002,3325,12494,202839,205613,212283
test-kept: manyan
	python3 tests/fuzz_kept.py ./manyan --runs 600 --seed 0 --also $(KEPT_SEEDS)

fuzz-kept: manyan
	python3 tests/fuzz_kept.py ./manyan --runs $(RUNS) --seed $(SEED)

fuzz-workers: manyan
	python3 tests/fuzz.py workers ./manyan --runs $(RUNS) --seed $(SEED)

# BENCH_BASE=PATH, the binary of an earlier release BENCH_BASE_NAME, is timed
# in turn with this one; a spec slower than it fails, but one that
# BENCH_ALLOW_SLOWER=NAME,... names. Its -jit is measured too, and a spec that
# takes more instructions with -jit than the base's -jit fails, but one that
# BENCH_JIT_ALLOW_SLOWER=NAME,... names.
bench: manyan $(TLA_JAR) $(COMMUNITY)
	python3 bench/compare.py ./manyan --tlc "$(TLC)" \
		$(if $(BENCH_BASE),--base $(BENCH_BASE) --base-name $(BENCH_BASE_NAME)) \
		$(if $(BENCH_ALLOW_SLOWER),--allow-slower $(BENCH_ALLOW_SLOWER)) \
		$(if $(BENCH_JIT_ALLOW_SLOWER),--jit-allow-slower $(BENCH_JIT_ALLOW_SLOWER)) \
		$(if $(BENCH_IR_BASE),--ir-engine $(BENCH_IR) --ir-base $(BENCH_IR_BASE))

# tlaplus/Examples, pinned, with the TLAPS modules its CI puts on TLC's
# class path too. Move a pin with its date in the commit.
EXAMPLES_REV = ca168055339d5cbcee95b7eefcb97c1ee59f9914
TLAPM_REV = c8ddc44a80b621989f96a9ee2c371301c52b109f
EXAMPLES = $(OBJDIR)/Examples-$(EXAMPLES_REV)
TLAPM = $(OBJDIR)/tlapm-$(TLAPM_REV)
FULL_TLC = $(JAVA) -XX:+UseParallelGC -cp $(TLC_CP):$(abspath $(TLAPM)/library) tlc2.TLC

# Models of tlaplus/Examples pinned to TLC's counts, each within its time
# budget on CI (tests/examples_pins.py); test-examples-slow adds those over 10 s.
EXAMPLES_PINS = python3 tests/examples_pins.py ./manyan --examples $(EXAMPLES) \
	--library $(COMMUNITY) --library $(TLAPM)/library $(if $(ONLY),--only $(ONLY))

test-examples: manyan $(COMMUNITY) $(EXAMPLES) $(TLAPM)
	$(EXAMPLES_PINS)

test-examples-slow: manyan $(COMMUNITY) $(EXAMPLES) $(TLAPM)
	$(EXAMPLES_PINS) --slow

# ONLY=PATTERN picks models; MAX_RUNTIME=hh:mm:ss caps the manifest's runtime,
# or all takes every model; TIMEOUT=S kills a run past S seconds (900).
full-bench: manyan $(TLA_JAR) $(COMMUNITY) $(EXAMPLES) $(TLAPM)
	python3 bench/examples.py ./manyan --tlc "$(FULL_TLC)" --examples $(EXAMPLES) \
		--library $(COMMUNITY) --library $(TLAPM)/library \
		$(if $(ONLY),--only $(ONLY)) $(if $(MAX_RUNTIME),--max-runtime $(MAX_RUNTIME)) $(if $(TIMEOUT),--timeout $(TIMEOUT))

# The models tlaplus/Examples checks with Apalache, with -symbolic.
full-bench-symbolic: manyan $(APALACHE) $(COMMUNITY) $(EXAMPLES) $(TLAPM)
	python3 bench/symbolic.py ./manyan --apalache "$(APALACHE_RUN)" --examples $(EXAMPLES) \
		--library $(COMMUNITY) --library $(TLAPM)/library $(if $(ONLY),--only $(ONLY))

# etcd-io/raft, pinned: its trace validation, with the traces its
# interaction tests log (needs Go). ONLY=PATTERN picks traces.
RAFT_REV = 99f9ffb3d19c2dee73cc802737cd7e1e5f008986
RAFT = $(OBJDIR)/raft-$(RAFT_REV)

etcd-bench: manyan $(TLA_JAR) $(COMMUNITY) $(RAFT)
	python3 bench/etcd.py ./manyan --tlc "$(TLC)" --raft $(RAFT) \
		--library $(COMMUNITY) $(if $(ONLY),--only $(ONLY))

# etcd's own trace spec on the trace it ships, tla/example.ndjson, which
# must pass; MAX_TRACE=N keeps its first N events (the whole log: 9 minutes).
# ETCD_TIME is put before the check, to time it alone.
etcd-example: manyan $(COMMUNITY) $(RAFT)
	cd $(RAFT)/tla && JSON=example.ndjson $(if $(MAX_TRACE),MAX_TRACE=$(MAX_TRACE)) $(ETCD_TIME) $(abspath manyan) -allow-io \
		-DTLA-Library=$(abspath $(COMMUNITY)) -config Traceetcdraft.cfg Traceetcdraft.tla

$(OBJDIR)/raft-%:
	rm -rf $@.tmp && git init -q $@.tmp
	git -C $@.tmp fetch -q --depth 1 https://github.com/etcd-io/raft $*
	git -C $@.tmp checkout -q FETCH_HEAD && mv $@.tmp $@

$(OBJDIR)/Examples-%:
	rm -rf $@.tmp && git init -q $@.tmp
	git -C $@.tmp fetch -q --depth 1 https://github.com/tlaplus/Examples $*
	git -C $@.tmp checkout -q FETCH_HEAD && mv $@.tmp $@

$(OBJDIR)/tlapm-%:
	rm -rf $@.tmp && git init -q $@.tmp
	git -C $@.tmp fetch -q --depth 1 https://github.com/tlaplus/tlapm $*
	git -C $@.tmp checkout -q FETCH_HEAD && mv $@.tmp $@

$(COMMUNITY):
	rm -rf $@.tmp && mkdir -p $@.tmp
	curl -fsSL -o $@.tmp/modules.jar https://github.com/tlaplus/CommunityModules/releases/download/$(COMMUNITY_REV)/CommunityModules-deps.jar
	echo "$(COMMUNITY_SHA256)  $@.tmp/modules.jar" | shasum -a 256 -c -
	cd $@.tmp && unzip -q modules.jar '*.tla'
	mv $@.tmp $@

# The npm package (javascript/): manyan compiled to WebAssembly with
# Emscripten, its files in memory; the conformance suite runs it through
# javascript/cli.js. Evaluation nests as deep as natively, on a stack as
# large as Cygwin's. Binaryen inlines no function into another: the
# evaluator's frames stay small, so a browser's stack holds more of them.
EMCC ?= emcc
WASM_FLAGS = -O3 -std=c11 -sSUPPORT_LONGJMP=wasm -fwasm-exceptions \
	-sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=0,--flexible-inline-max-function-size=0
WASM_LDFLAGS = -sMODULARIZE -sEXPORT_ES6 -sENVIRONMENT=web,worker,node -sINVOKE_RUN=0 -sEXIT_RUNTIME \
	-sALLOW_MEMORY_GROWTH -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=64MB -sINITIAL_MEMORY=128MB -sFORCE_FILESYSTEM \
	-sEXPORTED_RUNTIME_METHODS=callMain,FS,HEAPU8,HEAPU32,UTF8ToString,stringToNewUTF8 \
	-sEXPORTED_FUNCTIONS=_main,_malloc,_free,_manyan_explore_args,_manyan_initial,_manyan_next,_manyan_eval,_manyan_check_ir_args,_manyan_error,_manyan_error_at,_manyan_ir_new,_manyan_ir_free,_manyan_ir_error,_manyan_ir_module,_manyan_ir_extends,_manyan_ir_add,_manyan_ir_constant,_manyan_ir_variable,_manyan_ir_param,_manyan_ir_define,_manyan_ir_function_def,_manyan_ir_recursive,_manyan_ir_instance,_manyan_ir_assume,_manyan_ir_theorem,_manyan_ir_bool,_manyan_ir_int,_manyan_ir_numeral,_manyan_ir_string,_manyan_ir_name,_manyan_ir_call,_manyan_ir_through,_manyan_ir_op,_manyan_ir_lambda,_manyan_ir_bounds,_manyan_ir_bind,_manyan_ir_let,_manyan_ir_if,_manyan_ir_case,_manyan_ir_record,_manyan_ir_record_set,_manyan_ir_field,_manyan_ir_path,_manyan_ir_except,_manyan_ir_at,_manyan_ir_fairness,_manyan_ir_model_value,_manyan_ir_model,_manyan_ir_assign,_manyan_ir_replace,_manyan_ir_locate,_manyan_ir_locate_part,_manyan_ir_label,_manyan_ir_assume_prove,_manyan_ir_axiom,_manyan_ir_nested,_manyan_ir_end,_manyan_ir_assign_in,_manyan_ir_replace_in

wasm: javascript/manyan.mjs
javascript/manyan.mjs: $(SRC) $(HDR)
	$(EMCC) $(WASM_FLAGS) $(WASM_LDFLAGS) $(SRC) -o $@
	cp LICENSE javascript/LICENSE

# test-tlasm.mjs installs CommunityModules and React.tla from GitHub with
# the native build, so it needs the network.
test-javascript: javascript/manyan.mjs manyan
	python3 tests/spec_runner.py "node $(abspath javascript/cli.js)" --strict --no-exec
	cd javascript && node test-paths.mjs
	cd javascript && node test.mjs
	cd javascript && MANYAN=$(abspath manyan) node test-tlasm.mjs

# The Rust crates (crates/): manyan-sys builds the library, manyan.c, manyan-std.c and manyan-comp.c,
# from source; manyan wraps it.
test-rust:
	@broken=$$(find -L crates -type l); if [ -n "$$broken" ]; then echo "links to nothing: $$broken"; exit 1; fi
	cargo fmt --manifest-path crates/Cargo.toml --all --check
	cargo clippy --manifest-path crates/Cargo.toml --workspace --all-targets -- -D warnings
	cargo test --manifest-path crates/Cargo.toml --workspace
	cargo package --manifest-path crates/Cargo.toml --workspace --allow-dirty

# The site gh-pages serves at manyan.julin.ai: docs/ as HTML pages in
# Temporal Typing's theme (scripts/build_docs.py, which needs
# Python-Markdown), the playground's WebAssembly beside them, and DieHard
# for it to start from.
site: javascript/manyan.mjs
	python3 scripts/build_docs.py $(OBJDIR)/site
	mkdir -p $(OBJDIR)/site/manyan
	cp examples/DieHard.tla examples/DieHard.cfg $(OBJDIR)/site/
	cp javascript/index.js javascript/engine.js javascript/worker.js javascript/manyan.mjs javascript/manyan.wasm $(OBJDIR)/site/manyan/
	cp scripts/install.sh $(OBJDIR)/site/install.sh
	git rev-parse HEAD > $(OBJDIR)/site/commit.txt

# The libraries manyan-cli.c links, statically, from pinned releases
# (deps/build.sh), and their tests. Nothing else builds or fetches them.
# ARCH is macOS's: arm64 or x86_64.
ARCH ?= $(shell uname -m)
DEPS = $(OBJDIR)/deps/$(shell uname)-$(ARCH)-$(firstword $(shell cat deps/build.sh deps/cygwin-wincrypt.h | cksum))
ifeq ($(shell uname),Linux)
DEPS_LDFLAGS = -static
endif
ifneq ($(filter CYGWIN%,$(shell uname)),)
# else it needs cyggcc_s-seh-1.dll beside it, which the release does not carry
DEPS_LDFLAGS = -static-libgcc
endif
ifeq ($(shell uname),Darwin)
DEPS_LDFLAGS = -arch $(ARCH) -mmacosx-version-min=11.0
endif

.PHONY: deps test-deps cli-flags

# make CLI_DEPS=1: the manyan command with those libraries, as releases have
# it: manyan-cli.c uses them under MANYAN_DEPS, and on Linux manyan.c looks
# names up with c-ares, not a static glibc's NSS. libmanyan never links them.
ifdef CLI_DEPS
CLI_CFLAGS = -DMANYAN_DEPS -I$(DEPS)/include
CLI_LIBS = $$(cat $(DEPS)/link)
ifeq ($(shell uname),Linux)
CLI_CFLAGS += -DMANYAN_CARES
endif
manyan: $(DEPS)/link deps/tls.h deps/unpack.h
endif

# for a build of the command not made by the rule above
cli-flags:
	@echo $(CLI_CFLAGS) $(CLI_LIBS)

$(DEPS)/link:
	sh deps/build.sh $(DEPS) $(ARCH)

deps: $(DEPS)/link

# The command as releases have it, with the libraries of CLI_DEPS, sanitized:
# tlasm's and -backend's fetching and unpacking are other code without them.
$(OBJDIR)/manyan-sanitize-deps: $(SRC) $(HDR) $(DEPS)/link deps/tls.h deps/unpack.h
	mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) -O1 -g -fsanitize=$(SANITIZERS) -fno-sanitize-recover=all $(SANITIZE_DEFS) -DMANYAN_DEPS $(if $(filter Linux,$(shell uname)),-DMANYAN_CARES) -I$(DEPS)/include $(SRC) $$(cat $(DEPS)/link) $(LDLIBS) -o $@

# Their tests with what the network has.
sanitize-net: $(OBJDIR)/manyan-sanitize-deps
	$(CLI_SANITIZE_ENV) python3 tests/tlasm.py $(OBJDIR)/manyan-sanitize-deps --net
	$(CLI_SANITIZE_ENV) python3 tests/backends.py $(OBJDIR)/manyan-sanitize-deps --net

# tlasm's and -backend's tests on it, with leaks checked at each exit.
sanitize-cli: $(OBJDIR)/manyan-sanitize-deps $(COMMUNITY)
	$(CLI_SANITIZE_ENV) python3 tests/tlasm.py $(OBJDIR)/manyan-sanitize-deps --community $(COMMUNITY)
	$(CLI_SANITIZE_ENV) python3 tests/backends.py $(OBJDIR)/manyan-sanitize-deps

# deps/unpack.h, what unpacks a package's or a checker's archive, under
# libFuzzer with ASan, UBSan and leak checking.
fuzz-unpack-libfuzzer: $(DEPS)/link
	mkdir -p $(OBJDIR)/corpus-unpack
	clang -O1 -g -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all -I$(DEPS)/include tests/fuzz_unpack.c $$(cat $(DEPS)/link) -o $(OBJDIR)/libfuzz-unpack
	$(OBJDIR)/libfuzz-unpack -max_total_time=$(FUZZ_TIME) -timeout=20 -rss_limit_mb=4096 -handle_xfsz=0 -close_fd_mask=1 -print_final_stats=1 -artifact_prefix=$(OBJDIR)/unpack- $(OBJDIR)/corpus-unpack tests/fuzz_unpack

$(DEPS)/link_test: deps/link_test.c deps/tls.h deps/unpack.h $(DEPS)/link
	$(CC) $(CFLAGS) $(DEPS_LDFLAGS) -I$(DEPS)/include deps/link_test.c $$(cat $(DEPS)/link) -o $@

test-deps: $(DEPS)/link_test
	$(DEPS)/link_test
	python3 deps/tls_test.py certs $(CURDIR)/$(DEPS)/bin/openssl $(DEPS)/certs
	python3 deps/tls_test.py run $(DEPS)/certs $(DEPS)/link_test
	python3 deps/unpack_test.py $(DEPS)/link_test

$(OBJDIR)/libmanyan.a: $(LIB_SRC) $(HDR)
	@mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) -fPIC -c manyan.c -o $(OBJDIR)/libmanyan.o
	$(CC) $(CFLAGS) -fPIC -c manyan-std.c -o $(OBJDIR)/libmanyan-std.o
	$(CC) $(CFLAGS) -fPIC -c manyan-comp.c -o $(OBJDIR)/libmanyan-comp.o
	rm -f $@ && $(AR) rcs $@ $(OBJDIR)/libmanyan.o $(OBJDIR)/libmanyan-std.o $(OBJDIR)/libmanyan-comp.o

# The manyan command, the library and its headers.
install: manyan $(LIB) $(OBJDIR)/libmanyan.a
	install -d $(DESTDIR)$(PREFIX)/bin $(DESTDIR)$(PREFIX)/lib $(DESTDIR)$(PREFIX)/include
	install manyan $(DESTDIR)$(PREFIX)/bin/
	install -m 644 $(OBJDIR)/libmanyan.a $(DESTDIR)$(PREFIX)/lib/
	install $(LIB) $(DESTDIR)$(PREFIX)/lib/
ifeq ($(SOEXT),dylib)
	install_name_tool -id $(PREFIX)/lib/$(LIB) $(DESTDIR)$(PREFIX)/lib/$(LIB)
endif
	install -m 644 manyan.h manyan-std.h $(DESTDIR)$(PREFIX)/include/

test-install:
	python3 tests/install_runner.py

test-docs:
	python3 tests/docs_runner.py

test-tmpdirs:
	python3 tests/tmpdirs_runner.py

# The runners size what they run at once by the memory there is, a cgroup's too.
test-workers:
	python3 tests/workers_runner.py

clean:
	rm -f manyan libmanyan.so libmanyan.dylib javascript/manyan.mjs javascript/manyan.wasm

lint: lint-reset
	clang-tidy --config-file=.clang-tidy $(SRC) -- $(CFLAGS)

# Every mutable global is reset between checks, or listed as kept (#502).
lint-reset:
	@mkdir -p $(OBJDIR)
	$(CC) $(CFLAGS) -O0 -fno-pic -fno-lto -w -c manyan.c -o $(OBJDIR)/reset.o
	python3 tests/reset_lint.py --self-test "$(CC)"
	python3 tests/reset_lint.py $(OBJDIR)/reset.o

# Run make lint first, then name the checks whose fixes to apply.
lint-fix:
	@test -n "$(strip $(CHECKS))" || { echo "Usage: make lint-fix CHECKS=check1,check2"; exit 1; }
	clang-tidy --config-file=.clang-tidy --checks='-*,$(CHECKS)' --fix $(SRC) -- $(CFLAGS)
