# RISC-V ITree Semantics

Formal RISC-V specification using Interaction Trees (ITrees) in Rocq/Coq.

## Features

- **ISA Extensions**: RV32I/RV64I base, M (multiply/divide), A (atomics), Zicsr (CSR), F (single-precision floating-point)
- **Virtual Memory**: Sv32/Sv39/Sv48/Sv57 page table translation
- **Instruction Decoder**: Binary decoding with correctness proofs
- **Case Studies**: LLVM-RISC-V bisimulation, macro-operation fusion, Koika ALU consistency

## Prerequisites

This project uses Nix for dependency management. Enter the development shell before building:

```bash
nix develop
```

## Building

### Core only (faster)

Builds the RISC-V ITree semantics without case studies:
- ISA extensions (RV32I/RV64I, M, A, Zicsr, F)
- Virtual memory translation (Sv32/Sv39/Sv48/Sv57)
- Instruction encoder/decoder with correctness proofs
- Interpreter and event handlers
- Unit tests for each extension (verified in Rocq)

```bash
make  # run from project root
# or: dune build --only-packages=coq-risc-v-itree
```

### RISC-V Simulator

Extract OCaml code from Coq and build the simulator:

```bash
# From project root: extract OCaml code
make extract

# Build the simulator
cd simulation
make sim
```

Run the simulator on ELF binaries:
```bash
make run TEST=<elf_file>
# or directly:
./_build/default/riscv_sim.exe <elf_file> [--max-steps N]
```

#### Running Tests

Run a single test:
```bash
make run TEST=benchmark/rv32ui-p-add
```

Run all benchmark tests:
```bash
make benchmark    # RV32 (79 tests covering I, M, A, F, Zicsr extensions)
make benchmark64  # RV64 (94 tests)
```

The benchmark suite includes:
- **rv32ui/rv64ui**: User-level integer instructions (I extension)
- **rv32um/rv64um**: Multiplication/division instructions (M extension)
- **rv32ua/rv64ua**: Atomic instructions (A extension)
- **rv32uf**: Single-precision floating-point (F extension)
- **rv32mi/rv64mi**: Machine-level tests (includes CSR instructions)
- **rv32si/rv64si**: Supervisor-level tests

The benchmark tests are from [riscv-tests](https://github.com/riscv-software-src/riscv-tests).

### With case studies

Builds the case studies in `theories/application/`:
- `llvm_riscv/`: LLVM IR to RISC-V semantic equivalence via ITree bisimulation
- `macro_fusion/`: Macro-operation fusion verification
- `koika/`: ALU consistency between Koika hardware design and ITree RISC-V semantics

Under `nix develop` environment, first obtain and compile the required external dependencies:

**Vellvm** (required for LLVM-RISC-V case study):

Vellvm is not included in this artifact due to size constraints. Clone it into the project root:
```bash
git clone https://github.com/vellvm/vellvm.git
cd vellvm && git checkout 072e7edcbd046db1eda9e525c199a1683e2f539a  # this exact commit is required; later versions may not be compatible
cd src && make -f RocqMakefile -j8
```

**Note:** Only the Rocq/Coq `.vo` files are needed (no OCaml extraction required).

**Koika** (required for Koika ALU case study):
```bash
make -C koika configure
dune build --root koika @@coq/all examples/rv/RVCore.vo
```

Then build the case studies:
```bash
make app
# or: dune build
```

### Clean
```bash
make clean
```

## Structure

| Category | Description | Lines |
|----------|-------------|-------|
| RISC-V Extensions | ISA extensions (RV32I/RV64I, M, A, Zicsr, F), instruction encoding/decoding, interpreter, events | ~12.5k |
| Virtual Memory | Sv32/Sv39/Sv48/Sv57 page table translation (`theories/vmem/`) | ~2.6k |
| Case Studies | LLVM-RISC-V bisimulation, macro-fusion, Koika ALU consistency (`theories/application/`) | ~2.6k |

## License

MIT
