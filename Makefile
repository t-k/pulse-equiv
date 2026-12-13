# pequiv: equivalence checking of LLVM IR function pairs.
CC = /usr/bin/clang
CFLAGS = -std=c11 -O2 -g -Wall -Wextra -Werror
SAN_CFLAGS = -std=c11 -O1 -g -fno-omit-frame-pointer -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all

.PHONY: all test test-asan test-consumers e2e-ir test-fuzz-smoke test-oracle test-f64 test-outbuf test-ovf test-span-synth test-tcb clean

all: build/pequiv

build/pequiv: src/pequiv.c src/attributes.h
	@mkdir -p build
	$(CC) $(CFLAGS) -o $@ $<

build/pequiv-asan: src/pequiv.c src/attributes.h
	@mkdir -p build
	$(CC) $(SAN_CFLAGS) -o $@ $<

# Hand-written cases plus the PICT-generated operator pairs.
test: build/pequiv
	PEQUIV=build/pequiv test/run-tests.sh
	PEQUIV=build/pequiv python3 test/attributes.py
	PEQUIV=build/pequiv python3 test/report.py
	PEQUIV=build/pequiv python3 test/explain.py
	PEQUIV=build/pequiv python3 test/oracle.py
	PEQUIV=build/pequiv python3 test/suite.py
	PEQUIV=build/pequiv python3 test/compare.py
	python3 test/span-scaffold.py
	test/shell-abort.sh
	test/solver-portfolio.sh

# The same suite against the ASan+UBSan build.
test-asan: build/pequiv-asan
	PEQUIV=build/pequiv-asan ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 UBSAN_OPTIONS=print_stacktrace=1 test/run-tests.sh
	PEQUIV=build/pequiv-asan ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 UBSAN_OPTIONS=print_stacktrace=1 python3 test/attributes.py

# Emit fresh consumer IR under build/e2e without running Z3 checks.
e2e-ir: build/pequiv
	rm -rf build/e2e
	E2E_EMIT_ONLY=1 PEQUIV=build/pequiv test/e2e-consumers.sh

# libFuzzer + ASan + UBSan build (uses Homebrew LLVM clang on macOS when present).
FUZZ_CC ?= $(shell for c in /opt/homebrew/opt/llvm@22/bin/clang /opt/homebrew/opt/llvm/bin/clang; do [ -x "$$c" ] && echo "$$c" && exit 0; done; command -v clang)
FUZZ_SDK ?= $(shell xcrun --show-sdk-path 2>/dev/null)
FUZZ_SYSROOT := $(if $(FUZZ_SDK),-isysroot $(FUZZ_SDK),)
FUZZ_CFLAGS = $(FUZZ_SYSROOT) -std=c11 -O1 -g -fno-omit-frame-pointer -Wall -Wextra -Werror -Wno-unused-function -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all

build/pequiv-fuzz: fuzz/fuzz_pequiv.c src/pequiv.c src/attributes.h
	@mkdir -p build
	$(FUZZ_CC) $(FUZZ_CFLAGS) -o $@ $<

# Short libFuzzer smoke test seeded with all fixture .ll files.
FUZZ_SECONDS ?= 10
test-fuzz-smoke: build/pequiv-fuzz
	@corpus=$$(mktemp -d "$${TMPDIR:-/tmp}/pequiv-fuzz-corpus.XXXXXX"); \
	  cp test/fixtures/*.ll "$$corpus/" || { rm -rf "$$corpus"; exit 1; }; \
	  ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
	    build/pequiv-fuzz "$$corpus" -max_total_time=$(FUZZ_SECONDS) -max_len=8192; \
	  rc=$$?; rm -rf "$$corpus"; exit $$rc

# Experimental targeted-fuzzing (../targeted-fuzzing) smoke test using Apple clang + libtf_fuzzer.a.
TFUZZ_DIR ?= ../targeted-fuzzing
TFUZZ_PLAT := $(shell uname -sm | tr ' ' -)
TFUZZ_LIB ?= $(TFUZZ_DIR)/build/$(TFUZZ_PLAT)/libtf_fuzzer.a
build/pequiv-tfuzz: fuzz/fuzz_pequiv.c src/pequiv.c src/attributes.h $(TFUZZ_LIB)
	@mkdir -p build
	$(CC) $(SAN_CFLAGS) -Wno-unused-function -fsanitize=fuzzer-no-link fuzz/fuzz_pequiv.c $(TFUZZ_LIB) -pthread -o $@

.PHONY: test-tfuzz-smoke
test-tfuzz-smoke: build/pequiv-tfuzz
	@corpus=$$(mktemp -d "$${TMPDIR:-/tmp}/pequiv-tfuzz-corpus.XXXXXX"); \
	  cp test/fixtures/*.ll "$$corpus/" || { rm -rf "$$corpus"; exit 1; }; \
	  ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
	    build/pequiv-tfuzz "$$corpus" -max_total_time=$(FUZZ_SECONDS) -max_len=8192; \
	  rc=$$?; rm -rf "$$corpus"; exit $$rc

# Independent-oracle cross-check (llvm-as + native clang execution) across test/cases.tsv.
test-oracle: build/pequiv
	PEQUIV=build/pequiv python3 test/oracle-corpus.py

# Checked-path tests for IEEE 754 f64, writable output buffers, and span certificate synthesis.
test-f64: build/pequiv build/pair-checker
	PEQUIV=build/pequiv python3 test/f64.py

test-outbuf: build/pequiv build/pair-checker
	PEQUIV=build/pequiv python3 test/outbuf.py

test-ovf: build/pequiv build/pair-checker
	PEQUIV=build/pequiv python3 test/ovf.py

test-span-synth: build/pequiv verify-fstar
	python3 test/span-synth.py

# Trusted Computing Base (TCB) audit: F* soundness hygiene, driver audit, fstar/tokens round-trip, freshness.
test-tcb: build/pequiv build/pair-checker
	python3 tools/tcb-audit.py

# Real kernels from sibling repositories (skipped with a notice when a repository is absent).
test-consumers: build/pequiv
	PEQUIV=build/pequiv test/e2e-consumers.sh

clean:
	rm -rf build

# F* core: IR syntax, executable semantics, the definition of equivalence, and
# concrete evaluations checked by the normaliser.
FSTAR ?= $(HOME)/.local/share/toolchains/fstar/current/bin/fstar.exe
FSTAR_MODULES = IR Sem Equiv Sem.Test Sem.TestSlot Sem.TestIntr Sem.TestCrc Sem.TestDiv Sem.TestTbl Sem.TestF64 Sem.Lemmas Sem.Shift Trie Circuit Circuit.Test Circuit.Word Circuit.Arith Circuit.Shift Circuit.Mul Circuit.Div Sym.Scalar Sym.Ops Sym.Value Sym.Lanes Sym.Tbl Sym.Ptr Sym.Intr Sym.Crc Sym.Div Sym.F64 Sym.Instr Sym.Bits Sym.Slot Sym.Slot.Test Sym.Mem Sym.Mem.Test Sym.Run Sym.Merge Sym.Front Inputs Span.Live Span.Inv Span.Asg Miter Equiv.Span Span.Good Span.Obl Span.Thm Cnf Lrat Verdict Verdict.Span Refute Refute.Test Decode Verdict.Tokens

FSTAR_CACHE = build/fstar-cache
FSTAR_CHECKED = $(patsubst %,$(FSTAR_CACHE)/PEquiv.%.fst.checked,$(FSTAR_MODULES))

# One .checked file per module, rebuilt when the module or a module it names
# changes; independent modules are checked in parallel under `make -j`.
.PHONY: verify-fstar
verify-fstar: $(FSTAR_CHECKED)

# Extra flags for one module: FSTAR_FLAGS_<module>. The native CRC rows normalize in under a
# second by evaluation (--use_nbe; the option cannot be set inside a module) and in about three
# minutes with the default normalizer.
FSTAR_FLAGS_Sem.TestCrc = --use_nbe true
FSTAR_FLAGS_Sem.TestDiv = --use_nbe true
FSTAR_FLAGS_Sem.TestTbl = --use_nbe true
FSTAR_FLAGS_Sem.TestSlot = --use_nbe true
FSTAR_FLAGS_Sem.TestF64 = --use_nbe true

# Each check appends "module seconds" to build/fstar-times.txt, so the module on the
# critical path of a slow run can be read off afterwards.
$(FSTAR_CACHE)/PEquiv.%.fst.checked: proof/fstar/PEquiv.%.fst
	@mkdir -p $(FSTAR_CACHE)
	@start=$$(date +%s); $(FSTAR) $(FSTAR_FLAGS_$*) --include proof/fstar --cache_dir $(FSTAR_CACHE) --cache_checked_modules $< && \
	  echo "$* $$(( $$(date +%s) - start ))" >> build/fstar-times.txt
	@touch $@

build/fstar.deps: $(wildcard proof/fstar/PEquiv.*.fst) tools/fstar-deps.py
	@mkdir -p build
	python3 tools/fstar-deps.py proof/fstar '$$(FSTAR_CACHE)' > $@

-include build/fstar.deps

# The C translator (through Z3) against the F* semantics, on every function of the test
# corpus with concrete inputs. Needs `make test` and `make test-consumers` to have produced
# their IR under build/. About 100 s.
.PHONY: test-diff-fstar
test-diff-fstar: build/pequiv verify-fstar
	DIFF_MIN_FUNCTIONS=200 python3 test/diff-fstar.py

# The checker of the checked path (tools/check-pair.sh), extracted from PEquiv.Verdict.Tokens and
# compiled once: each pair is two number lists read at run time (PEquiv.Decode), so a pair costs
# the translation, the solver and the proof check, not an extraction and a compilation.
PAIR_ENTRIES = decodes problem check refute stuck params
build/pair-checker: $(FSTAR_CHECKED) tools/driver.ml tools/lrat_trim.ml
	@rm -rf build/pair-checker.tmp && mkdir -p build/pair-checker.tmp/cache
	@$(FSTAR) --include proof/fstar --include $(FSTAR_CACHE) --cache_dir build/pair-checker.tmp/cache --already_cached PEquiv \
	  --codegen OCaml $(patsubst %,--custard_entry PEquiv.Verdict.Tokens.%,$(PAIR_ENTRIES)) \
	  -o build/pair-checker.tmp/Kern.ml proof/fstar/PEquiv.Verdict.Tokens.fst > build/pair-checker.tmp/extract.log 2>&1 \
	  || { cat build/pair-checker.tmp/extract.log; exit 1; }
	@for e in $(PAIR_ENTRIES); do grep -q "^let rec pEquiv_Verdict_Tokens_$$e \|^let pEquiv_Verdict_Tokens_$$e " build/pair-checker.tmp/Kern.ml \
	  || { echo "build/pair-checker: the extraction has no PEquiv.Verdict.Tokens.$$e"; exit 1; }; \
	  echo "let $$e = pEquiv_Verdict_Tokens_$$e" >> build/pair-checker.tmp/Kern.ml; done
	@cp tools/driver.ml tools/lrat_trim.ml build/pair-checker.tmp/
	@cd build/pair-checker.tmp && PATH="/usr/bin:$$PATH" OCAMLPATH="$(dir $(FSTAR))../lib" opam exec --switch pequiv -- \
	  ocamlfind ocamlopt -O3 -w -a -package fstar.lib,unix -linkpkg Kern.ml lrat_trim.ml driver.ml -o checker > build.log 2>&1 \
	  || { cat build.log; exit 1; }
	@mv build/pair-checker.tmp/checker $@ && rm -rf build/pair-checker.tmp

# The number lists of `pequiv tokens` decode to the terms of `pequiv fstar` on the whole corpus,
# through F* alone (about 25 s; test/diff-fstar.py checks the same and runs the semantics too).
.PHONY: test-decode
test-decode: build/pequiv verify-fstar
	DECODE_MIN_FUNCTIONS=600 python3 test/decode-check.py

# The verified path on the consumer kernels (regenerates build/e2e first).
.PHONY: test-e2e-checked
test-e2e-checked: build/pequiv build/pair-checker e2e-ir
	test/e2e-checked.sh

# Span mode (every buffer length) on pulsetok's span_is_pure_ascii, with
# source and certificate mutants (needs ../pulsetok and verify-fstar).
.PHONY: test-span-checked
test-span-checked: build/pequiv verify-fstar
	test/span-checked.sh

# The two certified pairs of span mode must stay Equal; the Layer 2 test of
# the mutation run on the span modules (needs the IR from test-span-checked).
.PHONY: test-span-complete
test-span-complete: build/pequiv verify-fstar
	test/span-complete.sh
