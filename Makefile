.PHONY: all core app extract clean

# Default: build core only (excludes application folder)
all: core

# Build core RISC-V semantics only
core:
	dune build --only-packages=coq-risc-v-itree

# Build with application case studies
app:
	dune build

# Extract OCaml code from Coq semantics (outputs to simulation/risc-v-semantics/)
extract: core
	coqc -R _build/default/theories RiscVITree simulation/Extract.v

# Clean build artifacts
clean:
	dune clean
