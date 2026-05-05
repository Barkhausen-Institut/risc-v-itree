# Makefile for RISC-V test programs
#
# Requires RISC-V cross-compiler. Install with:
#   macOS:  brew tap riscv-software-src/riscv && brew install riscv-tools
#   Linux:  apt install gcc-riscv64-unknown-elf (or build from source)
#
# Set CROSS_COMPILE to match your toolchain prefix

CROSS_COMPILE ?= riscv64-unknown-elf-
CC = $(CROSS_COMPILE)gcc
OBJDUMP = $(CROSS_COMPILE)objdump

# RV32 flags
CFLAGS_RV32 = -march=rv32i -mabi=ilp32 -nostdlib -nostartfiles
LDFLAGS_RV32 = -T link.ld -Wl,-melf32lriscv

# RV64 flags
CFLAGS_RV64 = -march=rv64i -mabi=lp64 -nostdlib -nostartfiles
LDFLAGS_RV64 = -T link.ld

# RV32 with Zicsr (for CSR instructions)
CFLAGS_RV32_CSR = -march=rv32i_zicsr -mabi=ilp32 -nostdlib -nostartfiles

# Test programs
TESTS_RV32 = simple_test csr_test
TESTS_RV64 = simple_test_rv64

all: rv32 rv64

rv32: $(TESTS_RV32:=.elf)

rv64: $(TESTS_RV64:=.elf)

# RV32 build rule
simple_test.elf: simple_test.S link.ld
	$(CC) $(CFLAGS_RV32) $(LDFLAGS_RV32) -o $@ $<
	$(OBJDUMP) -d $@ > $(@:.elf=.dump)

# RV32 CSR test
csr_test.elf: csr_test.S link.ld
	$(CC) $(CFLAGS_RV32_CSR) $(LDFLAGS_RV32) -o $@ $<
	$(OBJDUMP) -d $@ > $(@:.elf=.dump)

# RV64 build rule
simple_test_rv64.elf: simple_test_rv64.S link.ld
	$(CC) $(CFLAGS_RV64) $(LDFLAGS_RV64) -o $@ $<
	$(OBJDUMP) -d $@ > $(@:.elf=.dump)

clean:
	rm -f *.elf *.dump

.PHONY: all rv32 rv64 clean
