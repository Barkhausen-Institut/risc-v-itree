# CSR test program
# Tests CSR read instruction

.section .text
.globl _start

_start:
    # Test: Read mhartid CSR
    csrr a0, mhartid    # a0 = mhartid (should be 0 for single-hart)

    # Store result for verification
    li   t0, 0          # expected value
    bne  a0, t0, fail   # if a0 != 0, fail

    # Test passed
    li   a0, 0          # a0 = 0 means PASS
    j    halt

fail:
    li   a0, 1          # a0 = 1 means FAIL
    j    halt

halt:
    ecall
    j    halt
