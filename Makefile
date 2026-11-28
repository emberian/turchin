# Build every module with plain `lean` (no Lake, no dependencies beyond the toolchain's Std).
#   make -j6            build all modules into .build/
#   make -j6 LOG=1      also keep each module's output in .build/log/<Module>.log
# A module's recipe fails if `lean` exits non-zero; nothing is truncated.
MODULES := $(basename $(notdir $(wildcard Turchin/*.lean)))
OLEANS  := $(MODULES:%=.build/Turchin/%.olean)

all: $(OLEANS)

.build/Turchin/%.olean: Turchin/%.lean
	@mkdir -p .build/Turchin .build/log
	@echo "lean $<"
	@/usr/bin/env bash -c 'set -o pipefail; s=$$(date +%s); LEAN_PATH=.build lean -o $@ $< 2>&1 | tee .build/log/$*.log; rc=$$?; echo "$* rc=$$rc secs=$$(( $$(date +%s) - s ))" >> .build/log/TIMES; exit $$rc'

# Import graph (generated: `make deps`).
include deps.mk

deps:
	@for f in Turchin/*.lean; do m=$$(basename $$f .lean); \
	  d=$$(sed -n 's/^import Turchin\.\([A-Za-z0-9_]*\).*/.build\/Turchin\/\1.olean/p' $$f | tr '\n' ' '); \
	  echo ".build/Turchin/$$m.olean: $$d"; done > deps.mk

clean:
	rm -rf .build

.PHONY: all deps clean
