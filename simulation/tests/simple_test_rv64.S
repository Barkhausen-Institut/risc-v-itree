# Simple RISC-V 64-bit test program
# Tests basic arithmetic and sets a0=0 on success (PASS)
# Convention: a0=0 means PASS, a0=(test_num<<1)|1 means FAIL

.section .text
.globl _start

_start:
    # Test 1: ADD instruction (64-bit)
    li   t0, 5          # t0 = 5
    li   t1, 3          # t1 = 3
    add  t2, t0, t1     # t2 = t0 + t1 = 8
    li   t3, 8          # expected result
    bne  t2, t3, fail1  # if t2 != 8, fail

    # Test 2: SUB instruction (64-bit)
    li   t0, 10         # t0 = 10
    li   t1, 4          # t1 = 4
    sub  t2, t0, t1     # t2 = t0 - t1 = 6
    li   t3, 6          # expected result
    bne  t2, t3, fail2  # if t2 != 6, fail

    # Test 3: ADDIW instruction (32-bit word operation on RV64)
    li   t0, 0x7FFFFFFF # max positive 32-bit
    addiw t2, t0, 1     # t2 = t0 + 1 (wraps in 32-bit, sign-extends)
    li   t3, 0xFFFFFFFF80000000  # expected: -2147483648 sign-extended
    bne  t2, t3, fail3  # if t2 != expected, fail

    # All tests passed
    li   a0, 0          # a0 = 0 means PASS
    j    halt

fail1:
    li   a0, 3          # (1 << 1) | 1 = 3
    j    halt

fail2:
    li   a0, 5          # (2 << 1) | 1 = 5
    j    halt

fail3:
    li   a0, 7          # (3 << 1) | 1 = 7
    j    halt

halt:
    # Infinite loop (or ecall to exit)
    ecall
    j    halt
