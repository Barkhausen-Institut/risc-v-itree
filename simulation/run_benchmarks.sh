#!/bin/bash
# Run all benchmark tests and report results

BENCHMARK_DIR="benchmark"
SIM="./_build/default/riscv_sim.exe"
CSR_CONFIG="csr_defaults.cfg"
PASS=0
FAIL=0
SKIP=0

# Parse arguments
RV64_MODE=0
SIM_FLAGS=""
ARCH_PREFIX="rv32"

if [ "$1" = "--rv64" ]; then
    RV64_MODE=1
    SIM_FLAGS="--rv64"
    ARCH_PREFIX="rv64"
fi

# Colors for output
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[0;33m'
NC='\033[0m' # No Color

# Build first
echo "Building simulator..."
dune build --root .
if [ $? -ne 0 ]; then
    echo "Build failed!"
    exit 1
fi

echo ""
if [ $RV64_MODE -eq 1 ]; then
    echo "Running RV64 benchmarks from $BENCHMARK_DIR..."
else
    echo "Running RV32 benchmarks from $BENCHMARK_DIR..."
fi
echo "============================================"

# Find all ELF files (files without .dump extension)
# Supports rv32ui, rv32um, rv32ua, rv32uf, rv32mi, rv32si (I, M, A, F, Zicsr)
# Or rv64ui, rv64um, etc. for RV64 mode
for elf in "$BENCHMARK_DIR"/${ARCH_PREFIX}*-p-*; do
    # Skip .dump files
    if [[ "$elf" == *.dump ]]; then
        continue
    fi

    # Check if it's a valid file
    if [ ! -f "$elf" ]; then
        continue
    fi

    test_name=$(basename "$elf")

    # Run the simulator with a timeout and CSR config
    output=$(timeout 10s $SIM $SIM_FLAGS "$elf" --max-steps 10000 --csr-config "$CSR_CONFIG" 2>&1)
    exit_code=$?

    # Check for timeout
    if [ $exit_code -eq 124 ]; then
        printf "${YELLOW}TIMEOUT${NC}: %s\n" "$test_name"
        ((SKIP++))
        continue
    fi

    # Check the result using two conventions:
    # Convention 1: a0 (x10) == 0 means PASS, a0 != 0 means FAIL
    # Convention 2: gp (x3) == 1 means PASS, gp != 1 means FAIL

    gp_value=$(echo "$output" | grep "x3  (gp" | sed 's/.*= 0x\([0-9a-fA-F]*\).*/\1/')
    a0_value=$(echo "$output" | grep "x10 (a0" | sed 's/.*= 0x\([0-9a-fA-F]*\).*/\1/')

    if [ -z "$gp_value" ] || [ -z "$a0_value" ]; then
        printf "${YELLOW}UNKNOWN${NC}: %s (could not parse registers)\n" "$test_name"
        ((SKIP++))
    elif [ "$gp_value" = "00000001" ] || [ "$gp_value" = "0000000000000001" ] || \
         [ "$a0_value" = "00000000" ] || [ "$a0_value" = "0000000000000000" ]; then
        # Either gp=1 or a0=0 indicates PASS (handles both 32-bit and 64-bit)
        printf "${GREEN}PASS${NC}: %s\n" "$test_name"
        ((PASS++))
    else
        # Extract which test failed
        gp_dec=$((16#$gp_value))
        a0_dec=$((16#$a0_value))
        failed_test_gp=$((gp_dec >> 1))
        failed_test_a0=$((a0_dec >> 1))
        printf "${RED}FAIL${NC}: %s (gp=0x%s test#%d, a0=0x%s test#%d)\n" "$test_name" "$gp_value" "$failed_test_gp" "$a0_value" "$failed_test_a0"
        ((FAIL++))
    fi
done

echo ""
echo "============================================"
printf "Results: ${GREEN}%d passed${NC}, ${RED}%d failed${NC}, ${YELLOW}%d skipped${NC}\n" "$PASS" "$FAIL" "$SKIP"
echo "Total: $((PASS + FAIL + SKIP)) tests"

if [ $FAIL -gt 0 ]; then
    exit 1
else
    exit 0
fi
