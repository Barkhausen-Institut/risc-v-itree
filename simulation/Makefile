# RISC-V ITree Simulation Makefile

.PHONY: all sim build clean run run32 run64 dump benchmark benchmark64

all: sim

# Build the simulator
sim:
	dune build --root .

# Alias for sim
build: sim

# Run a test in RV32 mode (usage: make run TEST=path/to/test)
run: sim
ifdef TEST
	dune exec --root . ./riscv_sim.exe -- $(TEST)
else
	@echo "Usage: make run TEST=path/to/test.elf"
	@exit 1
endif

# Alias for RV32 mode
run32: run

# Run a test in RV64 mode (usage: make run64 TEST=path/to/test)
run64: sim
ifdef TEST
	dune exec --root . ./riscv_sim.exe -- --rv64 $(TEST)
else
	@echo "Usage: make run64 TEST=path/to/test.elf"
	@exit 1
endif

# Dump ELF file (usage: make dump ELF=path/to/file)
dump: sim
	dune exec --root . ./elf_dump.exe -- $(ELF)

# Run all RV32 benchmarks
benchmark: sim
	./run_benchmarks.sh

# Run all RV64 benchmarks
benchmark64: sim
	./run_benchmarks.sh --rv64

# Clean build artifacts
clean:
	dune clean --root .
